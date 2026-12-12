# Exact dispatch with a shared thermal budget

**MODEL / CHECKER · [issue 11](https://github.com/aska-physical/optifab/issues/11).**
The two campuses can serve 247 MWh of IT work in [this day](day.json).
The minimum variable utility energy is **1810/7 MWh**. Including fixed terms
gives **1210424/4375 MWh**. The minimum depends on a hypothetical electrical
loop model. No plant was measured or controlled.

The tight constraint is easier to see by changing just one hour. Hours
14–16 have 51 MWh of net cooling and 5 MWh of storage between the two sites.
Even if every other hour leaves the stores full, **56 MWh** is the most
that fits. This allocation attains it.

| Hour (zero-based) | IT demand | Cool site | Warm site | Total thermal draw |
|---|---:|---:|---:|---:|
| 14 | 18 | 8 | 10 | 1 |
| 15 | 19 | 9.5 | 9.5 | 2 |
| 16 | 19 | 9 | 10 | 2 |

The other hours can keep their original allocations. Raising hour 14 to
19 MWh leaves a 1 MWh shortfall even though every hour fits in isolation.
The solver returns the three offending indices and the exact deficit.

## Inputs and assumptions

The reference [ledger](../../results/ledger.json) supplies the two identical
10 MW plants, each with a 2.5 MWh thermal store, capture fraction 0.85 and
fixed heat 0.21270664 MW. The [plant model](../../docs/MODEL.md) supplies
the heat balance and assumptions A-1 to A-4. Temperatures, hourly demand,
capacity limits and the extra electrical cost law define a scenario.

* Under A-4 the **sorption** COP at recooling temperature T in °C is
  `0.62 × (58 − T) × 12 / ((T − 18) × 28)`. The hot and cold absolute
  temperature factors cancel when dividing by the design COP.
  Divide fixed heat by `0.85 × (1 + COP) − 1` for the self-cooling floor.
  Nonpositive gain or a floor above nameplate precludes this mode.
* At 30 °C and 38 °C the exact floors are 2658833/4712500 and
  18611831/6637500 MW. The example contracts round them **up** to 0.75 and
  3 MW. The LP permits fractional allocations. The witness also reports
  the solution with unrounded floors. Net cooling after fixed heat is set
  to 8 and 9 MW respectively.
* With the original **electrical** loop COP of 28, every feasible dispatch
  has variable cost 247 × 29/28 MWh. To test a site-dependent slope, we
  assume `COP_loop(T) = 28 × 12 / (T − 18)`, anchored at 30 °C. This
  inverse temperature-lift sensitivity is a scenario choice without a
  datasheet. It gives slopes 87/84 and 89/84. As in the ledger, add
  `aux + other − passive / COP_loop` for each site-hour. The affine
  accounting charges all IT work at its site's slope, including bursts.
  It omits recharge energy and changes in pump power during discharge.
* Both sites stay on. No startup, migration, inter-slot deferral, store
  recharge, loss, discharge-rate limit or terminal reserve is modelled.
  Pre-screen other plant limits before specifying the operating bounds.
  The gate replay spends positive whole-Wh debits with the eleven fixed
  margins unchanged. It does not establish a safe hardware transition.

## Linear program and reconstruction

For site i and slot t, let x be IT energy and h be heat charged to storage.
All entries are exact fractions in MWh per slot. Convert power bounds using
the slot duration before calling [the kernel](../../optifab/dispatch.py).

```text
minimize   Σᵢₜ cᵢₜ xᵢₜ
subject to Σᵢ xᵢₜ = Dₜ                         each slot
           Lᵢₜ ≤ xᵢₜ ≤ Uᵢₜ                    each site and slot
           hᵢₜ ≥ 0, hᵢₜ ≥ xᵢₜ − Fᵢₜ           F = gross cooling minus fixed heat
           Σₜ hᵢₜ ≤ Bᵢ                         each site
```

The smallest possible draw is `max(0, x − F)`. For a full cooling outage,
F is negative fixed heat, so even an idle site consumes storage. Nonnegative
draws and no recharge make the last inequality sufficient for all prefixes.

Subtract the mandatory loads L from demand and their draws from budgets.
Let K be F clipped to [L,U]. Each slot sends residual work through two
bands per site, both at cost c. Up to K−L goes straight to the sink.
Up to U−K goes through a site node whose sink edge enforces its remaining
budget. Filling the first band before the second minimizes draw at fixed
load. Any split uses at least that much storage. This gives the same
feasible loads and objective as the LP.

The solver uses successive shortest augmenting paths, including reverse
edges to reassign earlier choices. After each search it updates potentials
by distances capped at the sink distance. Reduced costs remain nonnegative.
Clearing denominators gives integral capacities, so each augmentation moves
at least one scaled unit. The checker needs only one pass over the cells.

## How to check either answer

For feasible loads the verifier recomputes conservation, bounds, cumulative
draw and energy. For slot prices p and nonnegative site tolls m, every
feasible energy is at least

```text
Σₜ pₜ Dₜ − Σᵢ mᵢ Bᵢ + Σᵢₜ min over z in {L,K,U} of
    ((cᵢₜ − pₜ) z + mᵢ max(0, z − Fᵢₜ)).
```

This follows by adding the demand equalities and nonpositive weighted
budget excesses to the objective, then minimizing each piecewise affine term.
Equality proves optimality, including off-grid alternatives. The reference
tolls are 1/42 and 0. Dropping the floors lowers variable cost to 10825/42
MWh and leaves the warm site below its physical floor in hour zero.

A refusal can show excess mandatory load, excess mandatory heat or a set S
of slots with insufficient capacity. For S, site i can serve at most
`min(Σ_S U, Σ_S K + remaining_budget)`. The sum of these bounds must cover
demand in S. When routing stalls, the slots reachable from the source give
a violated cut. Its shortfall equals the unsent work. This also explains
why a spare MWh elsewhere in the day may be unusable.

## Replay and proof scope

Run from the repository root with Python 3.10 or later. The study uses the
standard library. The existing PlantGate executable enables the additional
four-debit replay when built.

```bash
python3 -I -B studies/campus-dispatch/day.py
python3 -I -B tests/test_dispatch.py
python3 -I -O -B tests/test_dispatch.py
python3 -I -B -W error tests/test_dispatch.py
```

The [independent oracle](../../tests/dispatch_oracle.py) enumerates grid splits
and keeps the cheapest prefix for each cumulative store state. It also
recomputes the floors with full reversible COPs in kelvin. The suite compares
600 seeded small problems and the quarter-MWh reference grid, checks
sub-grid failures and kills six checker mutations.

The [standalone proof](lean/Dispatch.lean) uses Lean 4.36.0 and Init. Build
the Lake project in `lean/` and replay module `Day` with the fresh kernel
checker. The original PlantGate project keeps its own toolchain.

* `splitExact` proves the two-band projection for any per-cell allowance.
* `weakDuality`, `optimal` and `infeasible` cover the residual network.
  A competitor may refine the integer energy unit by any factor. Taking a
  common denominator covers rational competitors. Capacity premiums cover
  the positive excess of price over slope or slope plus store toll.
* [Day.lean](lean/Day.lean) checks the 24 individual hours. `Day.reference`
  proves the optimum in units of 1/336 MWh, including the variable cost of
  the floors. `Day.peakWindow` checks feasibility at 18 MW and rules out
  19 MW in hour 14 at every refinement.

The proof checks an independently encoded instance and the certificate
mathematics. The Python implementation, data translation, physical
assumptions and off-grid interpretation remain outside its kernel. This
study applies standard flow and duality results to OptiFab's open placement
problem. It claims no new general optimization method or measured savings.
