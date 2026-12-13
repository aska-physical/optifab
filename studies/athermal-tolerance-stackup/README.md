# Athermalised Tolerance Stackup, Correlated Thermal RSS Failure, and CNC Offset Clearance

Root-sum-square (RSS) tolerance budgets fail silently in multi-material assemblies because a shared ambient temperature excursion $\Delta T$ couples every component's expansion linearly rather than independently. Thermal shifts add in $\ell_1$, not $\ell_2$, and even a hybrid budget that keeps correlated thermal drift exact while taking geometric RSS over part tolerances leaves the Cauchy–Schwarz gap between $\|t\|_2$ and $\|t\|_1$ unguarded.

This study provides a self-contained, four-layer exact certificate package (Lean 4 core proofs, canonical JSON artifact, exact rational Python verifier + mutation suite, and an independent ISO C11 verifier and benchmark) covering five sharp results over $\mathbb{Z}$ and $\mathbb{Q}$.

## Exact Affine Clearance Model

Consider an $n$-component linear mating chain with signed sensitivities $s_i \in \{-1, +1\}$, nominal lengths $L_i > 0$, linear coefficients of thermal expansion $\alpha_i \ge 0$, manufacturing half-tolerances $t_i \ge 0$, nominal clearance $C_0$, and operating excursion $\Delta T \in [\Delta T_{\min}, \Delta T_{\max}]$:

$$
C(\Delta T, \delta) = C_0 + S_{\mathrm{th}}\,\Delta T + \sum_{i=1}^n s_i \delta_i, \qquad S_{\mathrm{th}} := \sum_{i=1}^n s_i L_i \alpha_i, \qquad |\delta_i| \le t_i.
$$

All certificate quantities use an exact fixed-point integer grid with zero floating-point rounding in the decision path:

| Quantity | Unit | Exact integer relation |
|---|---|---|
| Component length $L_i$ | $\mathrm{cm}$ | $L_i \in \mathbb{Z}_{>0}$ |
| CTE $\alpha_i$ | $0.1\;\mathrm{ppm/K}$ ($10^{-7}\,\mathrm{K}^{-1}$) | $\alpha_i \in \mathbb{Z}_{\ge 0}$ |
| Thermal sensitivity $S_{\mathrm{th}}$ | $\mathrm{nm/K}$ | $1\;\mathrm{cm} \times 10^{-7}\,\mathrm{K}^{-1} = 1\;\mathrm{nm/K}$ |
| Nominal clearance $C_0$, tolerances $t_i$, deviations $\delta_i$ | $\mathrm{nm}$ | exact $\mathbb{Z}$ |
| Temperature excursion $\Delta T$ | $\mathrm{K}$ | exact $\mathbb{Z}$ |

The Python verifier independently evaluates every scenario both on this integer grid and in physical SI units ($\mathrm{m}$, $\mathrm{K}$, dimensionless $\alpha$) using exact `fractions.Fraction` arithmetic.

## Theorem Families and Concrete Witnesses

Every theorem in `lean/AthermalTolerance/` is proved universally over arbitrary component lists over pure Lean 4 `Init` (zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, zero `propext`, zero `Quot.sound`, zero `Classical.choice` — all 89 exported theorems print empty axiom dependencies `[]` and pass `lake env leanchecker --fresh`).

| Family | Module | Theorems | Core exact result | Concrete witness in `certificate.json` |
|---|---|---:|---|---|
| 0. Structure & arithmetic | `Defs.lean`, `Arith.lean` | 30 | Signed corner sums, append linearity, sign-preserving integer order and rational cross-multiplication | Shared across all 5 scenarios |
| 1. Worst-case enclosure | `Interval.lean` | 10 | Sharp global box bounds $[C_{\min}, C_{\max}]$ with explicit valid corner witnesses $(\Delta T^*, \delta^*)$, exact box width $|S_{\mathrm{th}}|(\Delta T_{\max}-\Delta T_{\min}) + 2\sum t_i$, and soundness/completeness iff | Exhaustively cross-checked over all $2^{n+1}$ box vertices in Python & C11 |
| 2. Athermalisation hyperplane | `Athermal.lean` | 8 | $S_{\mathrm{th}} = 0 \iff$ temperature-invariant across all $\Delta T$; two-material law $L_1\alpha_1 = L_2\alpha_2$; $n$-material positive/negative chain balance; width collapse to $2\sum t_i$; unbounded drift whenever $S_{\mathrm{th}} \ne 0$ | Three-material optical bench ($10\,\mathrm{cm}$ Al 6061-T6 vs $50\,\mathrm{cm}$ Invar-36 + $20\,\mathrm{cm}$ Ti-6Al-4V): $S_{\mathrm{th}} = 0$, $[6000, 14000]\,\mathrm{nm}$ invariant across $[-60, +65]\,\mathrm{K}$ |
| 3. Cauchy–Schwarz & RSS failure | `RSS.lean` | 14 | $\|t\|_2^2 \le \|t\|_1^2 \le n\|t\|_2^2$ with uniform tightness; correlated thermal sum $\ge \ell_2$ (strict for $\ge 2$ positive terms); general RSS under-certification theorem | Five-component steel/Al/brass CNC spindle ($C_0 = 62000\,\mathrm{nm}$, $\Delta T = +40\,\mathrm{K}$): full RSS passes ($2.076\times 10^9 < 3.844\times 10^9$), hybrid exact-thermal + geometric-RSS also passes ($9.33\times 10^6 < 4240^2 = 1.798\times 10^7$), while valid corner $[1500, 2000, 1000, -1200, 800]\,\mathrm{nm}$ strictly binds at $-2260\,\mathrm{nm}$ |
| 4. CNC offset & serial Minkowski | `CNC.lean` | 13 | Monotone effective tool radius $r_{\mathrm{eff}}(\Delta T) = r_{\mathrm{tool}} + \varepsilon_{\mathrm{runout}} + \varepsilon_{\mathrm{defl}} + r_{\mathrm{tool}}\alpha_{\mathrm{tool}}\Delta T$, exact non-overcut and slot-clearance iff, explicit overcut witness, same-sign Minkowski additivity, and strict opposing-sign thermal cancellation tightening | $3\,\mathrm{mm}$ carbide endmill: passes at $\Delta T_{\max}=30\,\mathrm{K}$ ($4460\,\mathrm{nm}$ fillet margin, $920\,\mathrm{nm}$ slot margin) and overcuts by $2160\,\mathrm{nm}$ at $\Delta T_{\max}=120\,\mathrm{K}$; serial bracket+strut cancellation tightens worst-case min by $+180000\,\mathrm{nm}$ (rescuing decoupled $-171140\,\mathrm{nm}$ to coupled $+8860\,\mathrm{nm}$) |
| 5. Fixed-point scaling & `binary64` flip | `Scaling.lean` | 14 | Positive scale factor $K > 0$ preserves $S_{\mathrm{th}}$, bounds, signs, and athermalisation identically; exact rational vs IEEE-754 `binary64` sign-flip proof | Scale invariance verified at $K \in \{1, 10^3, 10^6\}$; exact $\frac{1}{10}+\frac{2}{10}-\frac{3}{10}-2^{-55} = -2^{-55} < 0$ flips to $+2^{-55} > 0$ in IEEE-754 `binary64` (verified in Lean dyadic integers, Python `float`, and C11 `volatile double`) |

## Layout

```text
studies/athermal-tolerance-stackup/
├── README.md
├── certificate.json                        # Canonical SHA-256-sealed certificate
├── check.sh                                # End-to-end 4-layer verification script
├── lean/
│   ├── lakefile.toml
│   ├── lean-toolchain                      # leanprover/lean4:v4.36.0
│   ├── AthermalTolerance.lean              # Root import + 89 #print axioms checks
│   └── AthermalTolerance/
│       ├── IntCore.lean                    # Axiom-free integer ring & order core
│       ├── Defs.lean
│       ├── Arith.lean
│       ├── Interval.lean
│       ├── Athermal.lean
│       ├── RSS.lean
│       ├── CNC.lean
│       └── Scaling.lean
├── python/
│   ├── verify_athermal_tolerance.py        # Stdlib exact int + SI Fraction verifier
│   └── test_mutations.py                   # 83-mutant kill suite (Python + optional C11)
└── src/
    └── athermal_tolerance_cert.c           # Standalone ISO C11 verifier + --bench
```

## Verification and Reproduction

Run the full verification suite from the study directory (or repository root):

```bash
./studies/athermal-tolerance-stackup/check.sh
```

`check.sh` verifies six independent layers:

1. **Python 3-mode parity and read-only invariance:** runs `verify_athermal_tolerance.py certificate.json` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, checks byte-identical stdout, and confirms `certificate.json` SHA-256 is unchanged.
2. **Mutation-kill suite:** runs `test_mutations.py` across all three Python invocation modes (`83/83` distinct real mutants killed: digest/schema/type corruption, rehashed semantic counterexamples across all 5 scenarios, and direct formula-bug mutants).
3. **Strict ISO C11 (`-O3`) parity and throughput benchmark:** compiles `src/athermal_tolerance_cert.c` with `-std=c11 -O3 -Wall -Wextra -Werror -pedantic`, verifies byte-identical stdout against Python, and runs `--bench 2000000` (data-dependent multi-assembly + CNC fillet evaluations timed via C11 `timespec_get`, ~21M evaluations/sec on a single x86-64 core).
4. **C11 ASan + UBSan + LeakSanitizer:** recompiles with `-fsanitize=address,undefined` and `ASAN_OPTIONS=detect_leaks=1`, verifies byte-identical output on `certificate.json`, and runs all 76 JSON certificate mutants through the sanitised C11 binary (`76/76` killed, zero leaks or UB).
5. **Lean 4 + `leanchecker --fresh`:** runs `lake build` and `lake env leanchecker --fresh AthermalTolerance` under `${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}`, asserting `89/89` axiom-free theorems (`[]`), `0` warnings, and zero forbidden proof tokens (`sorry`, `admit`, `axiom`, `native_decide`).
6. **Canonical regeneration parity:** regenerates `certificate.json` into a temporary file via `--write` and verifies byte-for-byte equality against the committed certificate.

## Scope and Limits

The clearance functional captures first-order linearised thermal expansion under a spatially uniform excursion $\Delta T$ and additive linear manufacturing tolerances. It does not model non-linear temperature-dependent CTE curves $\alpha(T)$, transient thermal gradients across a structure, contact Hertzian compliance, or 3D GD&T datum shifts with rotational coupling. Within the linear 1D stackup and radial toolpath envelope model, however, every bound, equivalence, and failure witness is exact and formally certified over $\mathbb{Z}$ and $\mathbb{Q}$.
