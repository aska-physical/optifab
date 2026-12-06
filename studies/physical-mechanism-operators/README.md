<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact-$\mathbb{Q}$ Physical-Mechanism Control & Isolation Operators (`MODEL` / `CHECKER`)

Strictly add-only receiving-side **`MODEL` / `CHECKER`** module leaving `verify.py`, `loop.py`, `formal/`, `results/`, and `docs/` untouched. These are exact rational algebraic operators paired with a deterministic stdlib ODE companion — not physical plant measurements and not lexical analogies forced onto the datacenter plant model. Each operator carries both its verified operating regime and its constructive failure boundary so downstream hardware or fabrication-cell gates can reject unsafe parameter regimes directly.

## Six Physical-Mechanism Operator Families

1. **Omnidirectional Roller & `21`-Cell Hexagonal Active Bed:**
   - Exact 4-Mecanum Moore–Penrose minimum-slip inverse ($J J^+ = I_3$, $J n_0 = 0$, integer Parseval $4\|u\|^2 = \|Mu\|^2 + (n_0\cdot u)^2$, Pythagoras $\|J^+ v + \alpha n_0\|^2 = \|J^+ v\|^2 + 4\alpha^2$) with a wrong-null regression witness producing pure yaw drift `(0/1, 0/1, -1/1)`.
   - Constructive 1-D Helly preload placement interval solver eliminating backlash deadzone (`2 -> 0` zero wheels on $v=(1,1,0), F=3, b=1/4$), forced-negative minimax traction redistribution cutting peak wheel load `3/1 -> 2/1`, empty feasible-window obstruction ($F=9/4, b=1/2$), and 2-D Kamm lateral disturbance rejecting scalar-safe preload with margin `-5/4`.
   - `21`-cell disjoint hexagonal active roller bed over $\mathbb{Q}(\sqrt{3})$: three simultaneous payloads with `0/1` pairwise radial stretch, rosette inertia `24/1`, `0/1` 10-step rational Cayley $SE(2)$ radius drift versus Euler inflation `(257/256)^10`, stale-centroid handoff torque leak (`28/1`), and shared-cell Apollonius minimum scrub (`2/1`).
2. **Malcolm Smith Two-Terminal Inerter (`J-Damper` / TID):**
   - Exact-$\mathbb{Q}$ two-terminal reaction balance ($F_1 + F_2 = 0/1$) and common-mode translation invariance (`0/1` residual) versus grounded-mass common-mode leakage.
   - Deterministic stdlib RK4 & $H_\infty$ Tuned Inerter Damper companion: **`8.7904x`** peak attenuation, **`7.6034x`** 5%-settling-time reduction, and `0.00e+00` common-mode drift versus grounded-mass drift (`2.6277`), paired with the honest undamped-inerter obstruction (`3.9270 > 2.7778` peak) proving damping coupling is mandatory.
3. **Three-Phase EV Clarke–Park `dq` Co-Moving Decoupling:**
   - Exact Pythagorean frame rotation ($c^2 + s^2 = 1$ across four rational triples) giving `0/1` cross-axis $d$-$q$ leakage versus `4/1` leakage under a desynchronized frame, plus the strict dissipative round-trip bound $\eta_{\mathrm{drive}} \eta_{\mathrm{regen}} = 153/200 < \min(\eta_{\mathrm{drive}}, \eta_{\mathrm{regen}}) < 1$.
4. **Kamm Friction-Circle $\ell_2$-Ball Torque Vectoring:**
   - Exact-$\mathbb{Q}$ Pythagorean wheel traction limits: asymmetric `5/2` active torque-vectoring gain over an open differential, inner-wheel lateral saturation choking an open differential completely (`0/1` vs. `12/1`), and `0/1` gain under symmetric loading.
5. **Two-Stage $1/\omega^4$ Vibration Isolation Raft & Exact Impedance Matching ($\Gamma = 0$):**
   - At $\omega = 10$, cascaded 2-stage attenuation improves over 1-stage by `99/1` and coupled 2-DOF by `9701/99`, contrasted with the honest coupled 2-DOF upper-resonance obstruction at $\omega = 8/5$ (`975/79 = 12.34x` worse than 1-stage).
   - Exact wave/electrical reflection coefficient $\Gamma = (Z_2 - Z_1)/(Z_2 + Z_1)$ (`0/1` matched, exact $R + T = 1/1$ conservation), quarter-wave antireflective null (`0/1`), detuned reflection (`2/13`), and even-harmonic failure (`4/1`).
6. **Harrison Bi-/Tri-Material Thermal Nullspace & Quadratic MTE Ceiling:**
   - Exact-$\mathbb{Q}$ Steel/Brass gridiron eliminates linear thermal drift (`0/1`) while hitting the exact quadratic Middle Temperature Error ceiling `2240/51` (`43.92x` over uncompensated Steel on `[-20, +40] K`); three-material Cramer nullspace annihilates both linear and quadratic drift identically (`0/1`).

Every algebraic operator above mirrors a kernel-checked Pure-`Init` Lean `4.36.0` package (`[]` axioms, `leanchecker --fresh` exit `0`) hosted in [`Foundation-0/ground0`](https://github.com/Foundation-0/ground0) (`OmniRollerOperators`, `F1HypercarOperators`, `VehicleOperators`, `AeroMaritimeOperators`, `HorologyOperators`).

## Reproduce & Verify

```bash
python3 -I -B studies/physical-mechanism-operators/physical_operators.py --standalone --json | cmp -s - studies/physical-mechanism-operators/physical_operators_certificate.json
python3 -I -O -B studies/physical-mechanism-operators/physical_operators.py --check studies/physical-mechanism-operators/physical_operators_certificate.json
python3 -I -B -W error studies/physical-mechanism-operators/test_physical_operators_r5.py -v
```
