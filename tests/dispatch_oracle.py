"""Independent exhaustive reference for small dispatch grids. No solver imports."""

import json
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
from pathlib import Path


def floor_mw(recooling: Q) -> Q | None:
    """Recompute the physical floor from the initial ledger and MODEL §§2, 3, 13."""
    head = json.loads((Path(__file__).resolve().parents[1] / "results" / "ledger.json")
                      .read_text(encoding="utf-8"))["head"]
    plant, genes = head["plant"], head["start_genome"]
    kelvin = Q(27315, 100)
    hot, cold = 58 + kelvin, 18 + kelvin

    def reversible(ambient):
        return cold / (ambient - cold) * (hot - ambient) / hot

    if not 18 < recooling < 58:
        return None
    efficiency = Q(plant["cop_ppm"], 10**6) / reversible(30 + kelvin)
    cop = efficiency * reversible(recooling + kelvin)
    capture = Q(genes["capture_ppm"], 10**6)
    net = capture * cop - (1 - capture)
    wall = genes["wall_u_mw"] * plant["wall_area_m2"]
    fixed = plant["other_w"] + Q((wall + plant["ua_roof_mw_k"]) * plant["dt_mk"], 10**6)
    if net <= 0 or fixed > plant["p_it_w"] * net:
        return None
    return fixed / net / 10**6


def grid(demand, low, high, free, slope, budget, step) -> Q | None:
    """Minimum variable cost on a fixed MWh grid. Only IT allocations are quantized.

    Matrices are site-major. Enumerate all splits per slot, deriving the last
    site's allocation from conservation. Prefixes with identical cumulative
    thermal draws have identical feasible continuations, so keep the cheapest.
    """
    if step <= 0 or not budget:
        raise ValueError("expected a positive grid spacing and at least one site")
    sites = range(len(budget))
    states = {(Q(0),) * len(budget): Q(0)}
    for t, required in enumerate(demand):
        if required % step:
            return None
        ticks = [range(ceil(low[i][t] / step), floor(high[i][t] / step) + 1) for i in sites]
        choices = {}
        for prefix in product(*ticks[:-1]):
            last = required // step - sum(prefix)
            if last not in ticks[-1]:
                continue
            loads = [k * step for k in (*prefix, last)]
            draw = tuple(max(Q(0), loads[i] - free[i][t]) for i in sites)
            cost = sum(loads[i] * slope[i][t] for i in sites)
            if draw not in choices or cost < choices[draw]:
                choices[draw] = cost

        following = {}
        for used, paid in states.items():
            for draw, cost in choices.items():
                total = tuple(used[i] + draw[i] for i in sites)
                if any(total[i] > budget[i] for i in sites):
                    continue
                if total not in following or paid + cost < following[total]:
                    following[total] = paid + cost
        if not following:
            return None
        states = following
    return min(states.values())
