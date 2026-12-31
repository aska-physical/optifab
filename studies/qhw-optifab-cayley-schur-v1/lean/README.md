# `QhwCayleySchurZeroPi` (Pure-`Init` Lean `4.36.0`)

Standalone Pure-`Init` Lean `4.36.0` theorem library (`packages = []`, zero Mathlib, zero `sorry`, literal `[]` axiom set on all `225` public theorems) for `EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1`.

## What is proved

1. **Gaussian Integers $\mathbb{Z}[i]$ & Arbitrary-Dimension Complex Matrix Algebra:**
   - Full ring, conjugation, Brahmagupta–Fibonacci norm multiplicativity (`ziNormSq_mul`), finite complex sums (`cFinSum`), Hermitian adjoint $(AB)^\dagger = B^\dagger A^\dagger$, transpose $(AB)^T = B^T A^T$, and inner-product adjointness in arbitrary dimension $d$.
2. **Arbitrary-Dimension Matrix Cayley Transform & Complex Schur Complement:**
   - Left/right commutation $(I + Y)^{-1}(I - Y) = (I - Y)(I + Y)^{-1}$ and impedance–admittance equivalence $(I + Y)(Z - I) = (I - Y)(Z + I)$.
   - Universal Cayley unitarity defect identity $I - S^\dagger S = 2 A_{\mathrm{inv}}^\dagger (Y + Y^\dagger) A_{\mathrm{inv}}$ in arbitrary dimension $d$, proving exact unitarity $S^\dagger S = I$ for lossless networks ($Y + Y^\dagger = 0$) and reciprocity $S = S^T$ for symmetric networks ($Y = Y^T$).
   - Complex Schur-complement elimination preserves both reciprocity ($Y_{\mathrm{eff}} = Y_{\mathrm{eff}}^T$) and lossless anti-Hermiticity ($Y_{\mathrm{eff}}^\dagger = -Y_{\mathrm{eff}}$) in arbitrary block dimensions; scalar 1-port unitarity holds *iff* conductance $g = 0$.
3. **Exact Foster Reactance Residue Sum Rule & Slope Positivity:**
   - Universal $2\times 2$ adjugate linearity $\operatorname{adj}(\omega_1^2 C - L^\star) - \operatorname{adj}(\omega_2^2 C - L^\star) = (\omega_1^2 - \omega_2^2)\operatorname{adj}(C)$ implying $\sum_{k=1}^2 (-2i)\operatorname{Res}_{\omega_k} \mathsf{Z}(\omega) = C^{-1}$, verified on an explicit coupled 2-node witness ($\det C = 16$, rank-1 poles $\omega_1 = 1, \omega_2 = 2$), plus Foster slope term nonnegativity.
4. **Exact `0-π` Qubit Mode Decoupling (`det M = 2`) & Fabrication-Asymmetry Leakage Law:**
   - Exact symbolic congruences $M^T \mathsf{C}(C_1, C_2, C_{J1}, C_{J2}) M$ and $M^T \mathsf{L}^\star(\gamma_1, \gamma_2) M$ proving exact decoupling in the symmetric limit, topological preservation of the singular $\theta$ charge mode under arbitrary inductor mismatch, exact mode determinant $8 C C_J (C+C_J) q (q^2 - p^2)$, exact closed-form kinetic leakage $k_{\theta\zeta}^2 = C\varepsilon^2 / (C + C_J(1 - \varepsilon^2))$, and its exact fabrication-budget inversion equivalence.
5. **Caves Quantum-Limit Noise Bound (`595/199`), Friis Dominance & SQL Equipartition:**
   - Exact Caves thermal-vs-vacuum monotonicity and `595/199` variance-ratio witness ($G = 100, n_b = 2$), Friis first-stage gain dominance (`friis_first_stage_gain_dominance`), and exact SQL equipartition bound $2ab \le a^2 + b^2$ with uniqueness *iff* $a = b$.

## Replay

```bash
lake build QhwCayleySchurZeroPi VerifyAxioms
lake env lean VerifyAxioms.lean
LEAN_PATH="$(lake env printenv LEAN_PATH)" leanchecker --fresh QhwCayleySchurZeroPi
```
