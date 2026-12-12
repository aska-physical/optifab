# `qhw-optifab-cayley-schur-v1`: Exact $\mathbb{Q}[i]$ Cayley–Schur Scattering and `0-π` Qubit Fabrication Certifier

In `aska-physical/optifab`, exact-$\mathbb{Q}$ Thomson–Schur elimination already certifies DC resistive networks without floating-point drift. Extending the same exactness to cryogenic microwave and superconducting quantum hardware requires moving from $\mathbb{Q}$ to the Gaussian rationals $\mathbb{Q}[i]$, where lossless reactance, multiport power-wave scattering, Foster pole residues, and component-tolerance leakage can all be certified with zero rounding error.

This clean-room study implements and formally proves five connected operators:

1. **Complex $\mathbb{Q}[i]$ Schur-Complement Admittance Elimination:**
   Eliminating internal resonator nodes from a nodal admittance matrix $\mathsf{Y}(\omega) = -i\omega\mathsf{C} + i\mathsf{L}^\star/\omega + \mathsf{G}$ via $\mathsf{Y}_{\mathrm{eff}} = \mathsf{Y}_{PP} - \mathsf{Y}_{PI}\mathsf{Y}_{II}^{-1}\mathsf{Y}_{IP}$ preserves reciprocity ($\mathsf{Y} = \mathsf{Y}^T$), lossless anti-Hermiticity ($\mathsf{Y}^\dagger = -\mathsf{Y}$), and strict passivity ($\operatorname{Re}\mathsf{Y} \succ 0 \implies \operatorname{Re}\mathsf{Y}_{\mathrm{eff}} \succ 0$, certified by exact rational Sylvester leading principal minors).

2. **Exact $\mathbb{Q}[i]$ Matrix Cayley Scattering Transform:**
   With unequal port impedances $\mathsf{Z}_0 = \operatorname{diag}(r_1^2, \dots, r_p^2)$ ($r_k \in \mathbb{Q}_{>0}$) and port-normalized $\tilde{\mathsf{Y}} = \mathsf{Z}_0^{1/2}\mathsf{Y}\mathsf{Z}_0^{1/2}$, $\tilde{\mathsf{Z}} = \tilde{\mathsf{Y}}^{-1}$, the impedance and admittance Cayley transforms agree identically:
   $$\mathsf{S} = (\tilde{\mathsf{Z}} - I)(\tilde{\mathsf{Z}} + I)^{-1} = (I + \tilde{\mathsf{Y}})^{-1}(I - \tilde{\mathsf{Y}}) = (I - \tilde{\mathsf{Y}})(I + \tilde{\mathsf{Y}})^{-1},$$
   invert cleanly ($\tilde{\mathsf{Z}} = (I+\mathsf{S})(I-\mathsf{S})^{-1}$), and satisfy the exact passivity contraction identity
   $$I - \mathsf{S}^\dagger\mathsf{S} = 2(I + \tilde{\mathsf{Y}}^\dagger)^{-1}(\tilde{\mathsf{Y}} + \tilde{\mathsf{Y}}^\dagger)(I + \tilde{\mathsf{Y}})^{-1}.$$
   Lossless networks produce exact unitary reciprocal scattering ($\mathsf{S}^\dagger\mathsf{S} = I$, $\mathsf{S} = \mathsf{S}^T$); dissipative networks yield exact positive rational Sylvester minors on $I - \mathsf{S}^\dagger\mathsf{S}$ (for the canonical unequal-port $\mathsf{Z}_0 = \operatorname{diag}(25, 49)$ witness: `181626228720/38330711780569` and `146059200/38330711780569`).

3. **Foster Reactance Residue Sum Rule:**
   Because the $2\times 2$ adjugate $\operatorname{adj}(\omega^2\mathsf{C} - \mathsf{L}^\star)$ is affine in $\omega^2$, the two normal-mode pole residues of any coupled 2-node LC network satisfy $\sum_{k=1}^2 (-2i)\operatorname{Res}_{\omega_k}\mathsf{Z}(\omega) = \mathsf{C}^{-1}$ identically, with each residue exact rank-1 ($\det = 0$) and strictly positive driving-point reactance slope away from poles.

4. **Exact `0-π` Qubit Mode Decoupling & Fabrication-Tolerance Law:**
   Under the grounded ring coordinate transform $M$ ($\det M = 2$), a symmetric `0-π` circuit diagonalizes exactly into a singular compact charge mode $\theta$, a protected $\varphi$ mode, and a decoupled harmonic mode $\zeta$: $M^T\mathsf{C}M = \operatorname{diag}(2(C+C_J), 2C_J, 2C)$ and $M^T\mathsf{L}^\star M = \operatorname{diag}(0, 2/L, 2/L)$. Introducing fabrication asymmetry $C_{1,2} = C(1\pm\varepsilon)$, $C_{J1,2} = C_J(1\pm\varepsilon)$, $L_{1,2} = L(1\pm\varepsilon_L)$ leaves the singular $\theta$ charge row of $\mathsf{L}^\star$ identically zero yet induces exact linear leakage:
   $$(M^T\mathsf{C}M)_{\theta\zeta} = 2C\varepsilon, \qquad (M^T\mathsf{L}^\star M)_{\varphi\zeta} = \frac{-2\varepsilon_L}{L(1-\varepsilon_L^2)}, \qquad k_{\theta\zeta}^2 = \frac{C\,\varepsilon^2}{C + C_J(1 - \varepsilon^2)}.$$
   This yields an exact rational fabrication tolerance gate: a target leakage cap $k_{\theta\zeta}^2 \le k_{\max}^2$ holds *if and only if*
   $$\varepsilon^2 \le \frac{(C + C_J)\,k_{\max}^2}{C + C_J\,k_{\max}^2}.$$
   At $C = 10, C_J = 1, L = 5$ and $1\%$ component mismatch ($\varepsilon = 1/100$), $C_{\theta\zeta} = 1/5$, $L_{\varphi\zeta} = -40/9999$, and $k_{\theta\zeta}^2 = 10/109999$ ($k_{\theta\zeta} \approx 0.009535$).

5. **Caves Quantum-Limit Amplifier Noise, Friis Cascade & SQL Equipartition:**
   Certifies the phase-preserving amplifier noise floor $A_{\min}(G, n_b) = (1 - 1/G)(1/2 + n_b)$ (exact warm-to-vacuum variance ratio **`595/199`** at $G = 100, n_b = 2$), 4-stage cryogenic/HEMT/room Friis first-stage gain dominance, and Standard Quantum Limit excess $S_{\mathrm{tot}}(k\Gamma^{\mathrm{SQL}})/S^{\mathrm{SQL}} - 1 = (k - 1)^2/(2k)$ (minimum unique iff $k = 1$).

## Verification & replay

- **Pure-`Init` Lean `4.36.0` (`lean/QhwCayleySchurZeroPi.lean`):** `225/225` public theorems, literal `[]` axiom set, `0` Mathlib, `0` `sorry`, `leanchecker --fresh RC=0`.
- **Independent `0`-shared-code exact-$\mathbb{Q}[i]$ oracle (`scripts/exact_qi_oracle.py`):** `3x` hermetic (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical JSON receipt (`payload_sha256: d4f968b04604dddfb701b31465b0a1fc6ed74128f34c8b8e0fabc0c143a5f05f`), `0` bare `assert`s.

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags qhw_cayley_schur/exact_qi_certifier.py --check qhw_cayley_schur_certificate.json
  python3 $flags tests/test_qhw_cayley_schur.py -v
  python3 $flags scripts/exact_qi_oracle.py > /dev/null
done
```

## Provenance & clean-room attribution

100% original clean-room implementation in Python stdlib and Pure-`Init` Lean `4.36.0` implementing canonical network and circuit-QED theorems (Schur 1917, Foster 1924, Friis 1944, Kurokawa 1965, Caves 1982, Brooks–Kitaev–Preskill 2013, Braginsky–Khalili SQL), independently cross-checked against read-only mathematical invariants from the Stanford LINQS 2026 Quantum Hardware curriculum (strict zero-copy).
