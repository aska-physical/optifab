# Hinged Cayley–Rodrigues Chart-Switch Atlas

## Geometry and scope

Any nonzero integer quaternion $q = (w, x, y, z)$ with squared norm $N(q) = w^2 + x^2 + y^2 + z^2$ defines a rational rotation $R(q) = M(q) / N(q) \in SO(3)$ whose integer numerator $M(q)$ satisfies four exact algebraic laws without floating-point rounding or square roots:

- $M(q) M(q)^\top = N(q)^2 I_3$,
- $\det M(q) = N(q)^3$,
- $M(q_1 q_2) = M(q_1) M(q_2)$,
- $(w I_3 - [v]_\times) M(q) = N(q) (w I_3 + [v]_\times)$, where $v = (x, y, z)$.

Dividing by $w$ turns $M(q)$ into the Cayley–Rodrigues parametrisation in $u_0 = v / w$, which diverges as $w \to 0$ near half-turns. Pre-multiplying $q$ by a quarter-turn hinge shifts another component into the scalar slot while preserving $N(q)$, and negating the two complementary rows of the hinged Cayley numerator recovers $M(q)$ identically. Because $4 \max(w^2, x^2, y^2, z^2) \ge N(q)$ for every nonzero $q \in \mathbb{Z}^4$, selecting a dominant component places the active Cayley–Rodrigues vector inside the exact ball $\|u\|^2 \le 3$ across all of $SO(3)$.

Two scopes are kept strictly separate here:

1. **Universal cover (four charts).** The global no-blowup guarantee over $SO(3) \setminus \{0\}$ belongs to the four-chart atlas consisting of the primary chart and the $x$-, $y$-, and $z$-hinged charts.
2. **Executive hysteresis controller (two charts).** The discrete trajectory controller switches between the primary chart and the $x$-hinged chart only, leaving the primary chart when $2 w^2 \le N(q)$ and returning only when $4 w^2 \ge 3 N(q)$. That two-chart pair covers a corridor bounded away from the $w = x = 0$ equator, not all of $SO(3)$; the pinned trajectory stays inside that corridor, and the adversarial suite checks that escapes onto $w = x = 0$ or breaches of $\|u\|^2 \le 3$ are rejected even when hashes and result fields are recomputed.

## Formal verification

`lean/CayleyAtlas.lean` is a standalone Lean 4 development importing only `Init` (no Mathlib). It establishes 146 universally quantified constructive theorems: 45 in `CayleyZero` for a reflective sparse-polynomial normaliser whose soundness is proved constructively, and 101 in `CayleyAtlas` covering:

- exact quaternion norm multiplicativity, matrix orthogonality, determinant $\det M(q) = N(q)^3$, and composition homomorphism $M(q_1 q_2) = M(q_1) M(q_2)$;
- equivalence of the Cayley–Rodrigues numerator $c(w,x,y,z)$ with $M(q)$ and the defining Cayley linear equation $(w I_3 - [v]_\times) M(q) = N(q)(w I_3 + [v]_\times)$;
- chart equivalence, norm invariance, double-cover sign invariance, and $x$-hinge involution across all three hinged charts ($x$, $y$, $z$);
- constructive order proofs of the four-chart pigeonhole inequality, the universal four-chart cover (`four_chart_universal_cover`, yielding $0 < a^2$ and $\|u\|^2 \le 3$ in at least one chart for every nonzero $q$), primary-chart non-singularity on $2 w^2 > N(q)$, antipodal contraction on the $x$-hinge, and disjointness of the hysteresis switching bands.

Every theorem carries an explicit `#print axioms` check. All 146 receipts report zero axioms (`[]`), with no `sorry`, custom axioms, `native_decide`, or classical choice, and `leanchecker --fresh CayleyAtlas` replays the compiled environment from scratch.

## Executable certificate and independent verifiers

`python/verify_cayley_atlas.py` uses only the Python standard library (`int`, `fractions.Fraction`, `json`, `hashlib`). By default it runs in read-only verification mode against an existing certificate without modifying disk state; `--write` regenerates the canonical `certificate.json`. `src/cayley_atlas_cert.c` is an independent C11 verifier with its own JSON parser, SHA-256 implementation, and overflow-checked 128-bit integer arithmetic (`__int128`). Both verifiers replay every mathematical check independently and emit byte-identical reports.

Pinned certificate summary (`schema=cayley_atlas.v1`):

- **Quaternion algebra:** 8 nonzero quaternions, 72 orthogonality entries, 8 determinant checks, 72 defining Cayley linear equation entries, exact agreement across all 4 hinged charts, and 8 four-chart pigeonhole checks; 6 composition pairs with 54 exact matrix entries.
- **Antipodal blowup and floating-point control:** 16 exact integer scalings $q_k = (1, 2^k, 0, 0)$ for $k = 1 \dots 16$, where $\|u_0\|^2 = 4^k$ while the $x$-hinged norm contracts to $\|u_1\|^2 = 4^{-k} \le 1/4$ with 16/16 zero orthogonality defect. In IEEE-754 `binary64` at $k = 28$, $1.0 + (2^{28})^2$ loses the scalar term completely (`binary64_scalar_loss=1/1`).
- **Hysteresis trajectory:** 256 integer quaternion steps traversing the primary antipode $w = 0$ at step 128, split into 81 primary-chart steps and 175 $x$-hinged steps, with 256/256 active-chart matrix matches, exact peak active squared Rodrigues norm `193773/65536` ($\approx 2.9567 < 3$), 2 handoffs with exact integer-matrix continuity, 0 chatter events, and 0 singular steps.
- **Adversarial mutation suite:** 96 forged certificates across 8 tamper classes, with 96/96 rejected and 0 false accepts. Alongside 84 schema, input-hash, and result-forgery edits, 12 `semantic_invariant` counterexamples apply `rehash_set` (recomputing `inputs_sha256` and `results` after mutation) so rejection rests solely on mathematical guards: $w = x = 0$ corridor singularities, single-step chatter reversals, initial-band violation, an active Rodrigues norm breach ($\|u_1\|^2 = 201 > 3$), zero quaternions across all input arrays, and arithmetic-envelope overflow.

Passing `--bench` to the compiled C11 verifier times 2,000 sequential replays of the 256-step trajectory (512,000 hysteresis chart-switch and 128-bit checked Cayley-numerator evaluations) with a loop-carried data dependency and volatile sink using C11 `timespec_get`, preventing dead-code elimination or hoisting.

## Reproduction

Run:

```sh
./check.sh
```

The script verifies read-only immutability of `certificate.json`, checks Python parity across `-I -B`, `-I -O -B`, and `-I -B -W error`, confirms both Python and C11 reject a tampered certificate, compiles and runs the C11 verifier under `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` (including `--bench`) and under AddressSanitizer/UndefinedBehaviorSanitizer with leak detection, checks byte-identical reports across all runs, rebuilds the Lean package verifying all 146 zero-axiom receipts and `leanchecker --fresh CayleyAtlas`, and removes generated build artifacts.
