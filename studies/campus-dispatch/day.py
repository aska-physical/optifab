"""Reproduce the two-campus, 24-hour MODEL witness for OptiFab issue 11."""

import json
import sys
from dataclasses import replace
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))

from optifab.dispatch import Optimum, Problem, Refusal, Site, Slot, check, solve

HEAD = json.loads((ROOT / "results" / "ledger.json").read_text(encoding="utf-8"))["head"]
PLANT, START = HEAD["plant"], HEAD["start_genome"]
FIXED = (Q(PLANT["other_w"], 10**6) +
         Q((PLANT["ua_roof_mw_k"] + START["wall_u_mw"] * PLANT["wall_area_m2"])
           * PLANT["dt_mk"], 10**12))
CAP = Q(PLANT["p_it_w"], 10**6)
STORE = Q(START["pcm_kwh"], 1000)
DESIGN_COP = Q(PLANT["loop_cop_milli"], 1000)
TEMPERATURES = (Q(30), Q(38))
DEMAND = tuple(map(Q, [4]*6 + [8]*3 + [12]*3 + [16]*3 + [19]*2 + [15]*3 + [10]*2 + [6]*2))


def floor_mw(t: Q) -> Q | None:
    """A-4 with common hot/cold factors cancelled from the reversible COP ratio."""
    if type(t) is not Q:
        raise ValueError("expected rational recooling temperature")
    if not 18 < t < 58:
        return None
    sorption = Q(PLANT["cop_ppm"], 10**6) * (58 - t) * (30 - 18) / ((t - 18) * (58 - 30))
    gain = (1 + sorption) * Q(START["capture_ppm"], 10**6) - 1
    return FIXED / gain if gain > 0 and FIXED <= gain * CAP else None


def scenario(*, uniform=False, relax_floors=False, exact_floors=False) -> Problem:
    sites = []
    for t, net in zip(TEMPERATURES, (8, 9)):
        floor = floor_mw(t)
        if floor is None:
            raise ValueError("no self-cooling operating point")
        # A separately chosen dispatch contract in quarter-MW increments.
        # Only floors are rounded. Allocation remains continuous.
        low = floor if exact_floors else Q(ceil(4 * floor), 4)
        if relax_floors:
            low = Q(0)
        # Hypothetical site dependence for the electrical loop, distinct from A-4.
        cop = DESIGN_COP if uniform else DESIGN_COP * (30 - 18) / (t - 18)
        slot = Slot(low, CAP, Q(net), 1 + 1 / cop)
        sites.append(Site(STORE, (slot,) * len(DEMAND)))
    return Problem(DEMAND, tuple(sites))


def peak(mw: Q) -> Problem:
    """Change only the hour immediately preceding the two busiest hours."""
    return replace(scenario(), demand=DEMAND[:14] + (mw,) + DEMAND[15:])


def gate_replay(p: Problem, plan: Optimum) -> list[tuple[str, str]]:
    """PlantGate.gate input and expected output for each positive store debit.

    Fixed margins stay at their ledger values. Dynamic supply and cooling
    constraints are checked by the LP. No design change is proposed here.
    """
    if type(plan) is not Optimum:
        raise ValueError("expected a dispatch plan")
    check(p, plan)
    fixed = PLANT["fixed"]
    margins = " ".join(map(str, fixed))
    limit = HEAD["limit"]
    if not fixed or min(fixed) < 0 or max(fixed) > limit:
        raise ValueError("invalid fixed margins")

    def wh(q):
        scaled = q * 10**6
        if scaled.denominator != 1:
            raise ValueError("gate replay requires whole thermal Wh")
        return scaled.numerator

    lines = []
    for site, row in zip(p.sites, plan.load):
        remaining = wh(site.budget)
        for s, x in zip(site.slots, row):
            if x > s.free:
                cost = wh(x - s.free)
                cmd = f"h {limit} {remaining} {cost} ; {margins} ; {margins}"
                remaining -= cost
                lines.append((cmd, f"ok {remaining}"))
    return lines


def witness() -> dict:
    p = scenario()
    plan = solve(p)
    relaxed = solve(scenario(relax_floors=True))
    uniform = solve(scenario(uniform=True))
    exact = solve(scenario(exact_floors=True))
    if not all(type(x) is Optimum for x in (plan, relaxed, uniform, exact)):
        raise RuntimeError("unexpected infeasible reference day")
    if not any(x < s.low for site, row in zip(p.sites, relaxed.load) for x, s in zip(row, site.slots)):
        raise RuntimeError("relaxing floors should violate an operating floor")
    boundary, sustained = solve(peak(Q(18))), solve(peak(Q(19)))
    if type(boundary) is not Optimum or sustained != Refusal("cut", (14, 15, 16), Q(1)):
        raise RuntimeError("peak-window witnesses changed")
    static = sum(Q(PLANT["aux_w"] + PLANT["other_w"], 10**6) -
                 Q(PLANT["passive_w"], 10**6) * (s.slope - 1)
                 for site in p.sites for s in site.slots)
    return {
        "scope": "MODEL / 24 one-hour slots / no recharge / hypothetical loop COP",
        "fixed_heat_MW": FIXED,
        "demand_MWh": p.demand,
        "sites": [
            {"recooling_C": t, "self_cooling_MW": floor_mw(t),
             "operating_floor_MW": site.slots[0].low, "nameplate_MW": CAP,
             "cooling_net_of_fixed_heat_MW": site.slots[0].free,
             "slope": site.slots[0].slope, "store_MWh_th": site.budget,
             "draw_MWh_th": sum(max(Q(0), x - s.free) for s, x in zip(site.slots, row)),
             "allocation_MWh": row, "store_toll": toll}
            for site, t, row, toll in zip(p.sites, TEMPERATURES, plan.load, plan.tolls)],
        "demand_prices": plan.prices,
        "peak_window": {
            "hours_zero_based": sustained.indices,
            "limit_MWh": 3 * sum(s.slots[14].free for s in p.sites) + sum(s.budget for s in p.sites),
            "allocation_at_18_19_19_MWh": [row[14:17] for row in boundary.load],
            "deficit_at_19_19_19_MWh": sustained.deficit,
        },
        "variable_MWh": plan.cost,
        "fixed_utility_MWh": static,
        "utility_MWh": plan.cost + static,
        "variable_MWh_with_unrounded_floors": exact.cost,
        "variable_MWh_without_floors_infeasible_under_contract": relaxed.cost,
        "variable_MWh_uniform_COP": uniform.cost,
    }


def render() -> str:
    return json.dumps(witness(), indent=2, default=str, sort_keys=True) + "\n"


if __name__ == "__main__":
    expected = HERE / "day.json"
    if sys.argv[1:] == ["--write"]:
        expected.write_text(render(), encoding="utf-8")
    elif sys.argv[1:] or render() != expected.read_text(encoding="utf-8"):
        raise SystemExit("expected day.json to reproduce exactly (use --write to regenerate)")
    else:
        print("24-hour dispatch witness reproduced")
