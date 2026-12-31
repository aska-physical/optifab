# Exact rational Morse inertia and al-Bīrūnī shadow-flip certification

**MODEL / CHECKER.** This study certifies two exact rational constructions for optical-mount mechanics and spherical ray charts, verified independently across Python (`fractions.Fraction`), a standalone C11 arbitrary-precision rational oracle, and pure-`Init` Lean 4 proofs that depend on zero axioms. Every number in [certificate.json](certificate.json) is derived from the exact rational equations in [python/morse_biruni_cert.py](python/morse_biruni_cert.py); no physical mount or mirror cavity was measured here.

## Why exact rational inertia matters on near-singular mounts

A Stewart-platform hexapod mount near a kinematic singularity produces a symmetric $6 \times 6$ stiffness matrix $H$ whose smallest eigenvalue can sit below IEEE-754 double-precision rounding noise ($\approx 10^{-16} \|H\|$). When an ordinary floating-point eigensolver evaluates such a pose, roundoff can flip a small positive eigenvalue negative or collapse a genuine buckling mode to zero, misclassifying a strict local minimum as an unstable saddle (or the reverse).

Sylvester's law of inertia gives an exact algebraic alternative. Over $\mathbb{Q}$, symmetric Lagrange congruence reduces any symmetric matrix $H$ to a diagonal matrix $D = P^\top H P$ using invertible rational transforms (eliminating off-diagonal entries around nonzero diagonal pivots, and lifting pure $2 \times 2$ hyperbolic blocks $\begin{pmatrix} 0 & b \\ b & 0 \end{pmatrix}$ via the rational change of basis $x = u + v, y = u - v$). Because $P$ is invertible, the triple $(n_+, n_0, n_-)$ counting positive, zero, and negative diagonal entries of $D$ is invariant under every congruence $H \mapsto Q^\top H Q$. The negative count $n_-$ is the Morse index: $n_- = 0$ with $n_0 = 0$ certifies a strict local minimum, $n_0 > 0$ identifies a degenerate null direction, and $n_- \ge 1$ counts independent buckling directions. (In [certificate.json](certificate.json), inertia triples are recorded in the order `(n_+, n_0, n_-)` with `morse_index = n_-`, which maps directly onto the named fields of `Inertia(pos, neg, zero)` in [optifab/q/inertia.py](../../optifab/q/inertia.py).)

When an entry of $H$ is only known to lie inside a rational interval box $[H_{\mathrm{lo}}, H_{\mathrm{hi}}]$ around a midpoint $H_{\mathrm{mid}}$, the same rational congruence matrix $P$ for $H_{\mathrm{mid}}$ pushes the box forward to $P^\top H P$. Gershgorin disc bounds (bounding each eigenvalue within a radius equal to the sum of absolute off-diagonal row entries) are evaluated in exact rational arithmetic on the transformed box: if every Gershgorin interval stays strictly away from zero, the entire box has the same certified inertia and Morse index; if any interval touches or straddles zero, the certifier returns `UNDECIDED` rather than guessing.

### Pose stiffness results and floating-point discrepancies

The 15 hexapod stiffness cases follow the tripod and Dietmaier Stewart-platform pose families from the catoptric hexapod study (`studies/krawczyk-hexapod-catoptric/poses.py`, inlined into [python/morse_biruni_cert.py](python/morse_biruni_cert.py) so this study runs standalone on `main`). Each pose is tested against an exact unimodular congruence $Q^\top H Q$ ($\det Q = \pm 1$, verified via fraction-free Bareiss determinants) and compared against an IEEE-754 float64 Jacobi eigensolver both raw (sign of each computed eigenvalue) and with a relative zero tolerance of $10^{-12} \|H\|_F$.

| Pose case | Exact `(n_+, n_0, n_-)` | Morse | Float64 raw | Float64 `tol=1e-12` | Float64 min eig |
|---|---:|---:|---:|---:|---:|
| `balanced` | `(6, 0, 0)` | `0` | `(6, 0, 0)` | `(6, 0, 0)` | `9.244e-01` |
| `noisy` | `(6, 0, 0)` | `0` | `(6, 0, 0)` | `(6, 0, 0)` | `9.244e-01` |
| `near_1e3` | `(6, 0, 0)` | `0` | `(6, 0, 0)` | `(6, 0, 0)` | `1.064e-07` |
| `near_1e6` | `(6, 0, 0)` | `0` | `(6, 0, 0)` | `(5, 1, 0)` | `1.063e-13` |
| `near_1e8` | `(6, 0, 0)` | `0` | `(5, 0, 1)` | `(5, 1, 0)` | `-2.013e-16` |
| `near_1e10` | `(6, 0, 0)` | `0` | `(6, 0, 0)` | `(5, 1, 0)` | `3.903e-16` |
| `near_1e12` | `(6, 0, 0)` | `0` | `(5, 0, 1)` | `(5, 1, 0)` | `-1.048e-16` |
| `near_1e14` | `(6, 0, 0)` | `0` | `(6, 0, 0)` | `(5, 1, 0)` | `3.768e-16` |
| `singular_control` | `(5, 1, 0)` | `0` | `(5, 0, 1)` | `(5, 1, 0)` | `-1.929e-16` |
| `singular_tension_1e18` | `(5, 0, 1)` | `1` | `(5, 0, 1)` | `(5, 1, 0)` | `-1.929e-16` |
| `singular_compress_1e18` | `(6, 0, 0)` | `0` | `(5, 0, 1)` | `(5, 1, 0)` | `-1.929e-16` |
| `near_buckled_compress` | `(5, 0, 1)` | `1` | `(5, 0, 1)` | `(5, 0, 1)` | `-3.455e-03` |
| `balanced_heavy_compress` | `(4, 0, 2)` | `2` | `(4, 0, 2)` | `(4, 0, 2)` | `-1.615e+00` |
| `dietmaier_probe` | `(6, 0, 0)` | `0` | `(6, 0, 0)` | `(6, 0, 0)` | `5.016e-04` |
| `dietmaier_noisy_probe` | `(6, 0, 0)` | `0` | `(6, 0, 0)` | `(6, 0, 0)` | `5.016e-04` |

The three singular prestress poses illustrate the limitation of double-precision thresholds. In `singular_control`, `singular_tension_1e18`, and `singular_compress_1e18`, the float64 eigensolver returns the exact same minimum eigenvalue (`-1.929143e-16`), so raw signs call all three saddles while `tol=1e-12` calls all three degenerate. Exact rational congruence separates all three: zero prestress leaves one null mode `(5, 1, 0)`, axial tension creates one unstable direction `(5, 0, 1)`, and axial compression stabilises the pose to `(6, 0, 0)`. Across the 15 poses, float64 disagrees with exact inertia on **4/15** cases raw and **7/15** cases with `tol=1e-12`.

On the 5 interval-box tests, `box_balanced_tight` (radius $10^{-6}$), `box_near_1e3_tight` (radius $10^{-10}$), and `box_buckled_tight` (radius $10^{-8}$) are certified across their full boxes as `(6, 0, 0)`, `(6, 0, 0)`, and `(5, 0, 1)`. Both `box_singular_undecided` (radius $10^{-12}$ around a singular pose) and `box_near_1e3_wide_undecided` (radius $10^{-2}$ around a stiff pose) correctly return `UNDECIDED`.

As a matched control independent of hexapod geometry, the study generates 60 deterministic random symmetric $6 \times 6$ matrices across well-conditioned, rank-deficient, and ill-conditioned regimes, each paired with a random unimodular congruence $Q$. Exact congruence invariance holds on **60/60** matrices (total inertia sum `(206, 30, 124)`), while float64 misclassifies **16/60** raw and **14/60** at `tol=1e-12`. On this machine, building and checking the Python exact rational suite takes **218.6 ms** (`218,629 us`) compared with **17.6 ms** (`17,628 us`) for the float64 Jacobi loop, and the compiled C11 `-O3` oracle independently verifies the full 80-matrix and 240-shadow certificate in about **2.7 s**.

## Al-Bīrūnī's shadow involution and stereographic chart switching

### Historical formulation on its own terms

In *Ifrād al-Maqāl fī Amr al-Ẓilāl* (chapters 9 to 11), Abū al-Rayḥān al-Bīrūnī analyses two shadows cast by a single gnomon (*al-miqyās*) of positive length $h > 0$:

- The level or horizontal shadow, *al-ẓill al-mustawī* (also called *al-mabsūṭ*), cast onto a horizontal plane by a vertical gnomon of height $h$. For solar altitude $\alpha \in (0, \pi/2)$, its length is $s = h \cot \alpha$.
- The inverted or vertical shadow, *al-ẓill al-maʿkūs* (also called *al-mankūs*), cast onto a vertical wall by a horizontal gnomon of the same length $h$, giving $s' = h \tan \alpha$.

From the similarity of the two right triangles, al-Bīrūnī establishes the exact mean-proportional relation between the two shadows:

$$s \cdot s' = h^2, \qquad s' = \frac{h^2}{s}.$$

For fixed $h > 0$ and positive shadow $s > 0$, the map $s \mapsto h^2 / s$ is an order-reversing involution on $(0, \infty)$ with a unique fixed point at $s = s' = h$ (solar altitude $45^\circ$). Al-Bīrūnī explicitly records the boundary singularities: as altitude approaches the horizon ($\alpha \to 0$) or zenith ($\alpha \to 90^\circ$), one shadow vanishes ($s \to 0$) while its dual grows without bound and has no finite length.

### Exact rational isomorphism to stereographic pole flip

Identifying the meridian coordinate $s$ with radial circle inversion on $\mathbb{Q}^2 \setminus \{(0, 0)\}$,

$$\Phi_h(u, v) = \left(\frac{h^2 u}{R}, \frac{h^2 v}{R}\right), \qquad R = u^2 + v^2 > 0,$$

recovers al-Bīrūnī's one-dimensional law identically on the meridian $v = 0$ (where $\Phi_h(s, 0) = (h^2/s, 0)$) and satisfies the radial product $R \cdot R' = h^4$. Under the exact rational stereographic map onto the unit sphere $S^2$,

$$n_h(u, v) = \left(\frac{2 h u}{R + h^2},\; \frac{2 h v}{R + h^2},\; \frac{h^2 - R}{R + h^2}\right), \qquad \|n_h(u, v)\|^2 = 1,$$

applying $\Phi_h$ preserves $n_x$ and $n_y$ while negating $n_z$:

$$n_h(\Phi_h(u, v)) = \bigl(n_x,\; n_y,\; -n_z\bigr).$$

Setting the unit gnomon $h = 1$ matches the exact rational ray-normal parametrisation in the catoptric optics code (`studies/krawczyk-hexapod-catoptric/optics.py`), where $r = u^2 + v^2$ and $n_z(1/r) = -n_z(r)$. The circle $R = h^2$ (corresponding to al-Bīrūnī's $45^\circ$ fixed point $s = h$) maps to the sphere equator $n_z = 0$ and is fixed pointwise. Points with $0 < R < h^2$ lie in the northern hemisphere ($n_z > 0$) and flip to the southern hemisphere ($n_z < 0$), while the origin $(u, v) = (0, 0)$ is the singular pole mapping to $(0, 0, 1)$ whose dual diverges.

In three dimensions, the same inversion $\Psi_1(u) = u / \|u\|^2$ for $u \in \mathbb{Q}^3 \setminus \{0\}$ is the exact transition map between the two stereographic unit-quaternion charts (`chart = 0` and `chart = 1`) used in `poses.py` to represent `SO(3)` rotations without gimbal singularities: both charts produce the exact same unit quaternion and $3 \times 3$ rotation matrix whenever $u^{(1)} = u^{(0)} / \|u^{(0)}\|^2$.

### Regime boundaries and physical symmetry breaking

This correspondence is strictly algebraic and geometric. Showing that shadow inversion, stereographic pole flip, and `SO(3)` chart switching share the same rational inversion operator provides a clean exact-arithmetic certifier for dual-hemisphere charts; it does not claim that al-Bīrūnī had stereographic projection or quaternion atlases in mind when writing *Amr al-Ẓilāl*.

Nor does sphere-normal flip symmetry transfer automatically to the physical two-mirror cavity. In `optics.py`, the primary mirror sits at an offset $q_z = 3 + n_z$, which breaks reflection symmetry across the equator $n_z \mapsto -n_z$. For the rational witness $u_{\mathrm{north}} = 1/5$ and $u_{\mathrm{south}} = 5$ ($u_{\mathrm{north}} u_{\mathrm{south}} = 1$), the northern ray passes both spherical incidence checks with positive dot products (`7881/2197`, `14400013/33800000`), whereas its inverted southern partner hits a negative incidence product (`-4137/2197`) and a different focused residual (`-315359738557/549250000` vs `119/156250000`). Both the Lean library (`optics_cavity_offset_breaks_symmetry`) and the certificate verifier check this boundary explicitly.

## Formal verification in pure-`Init` Lean 4

The Lean package in [lean/](lean/) builds against Lean 4.36.0 using `Init` alone (no Mathlib, no `sorry`, no `admit`, no `axiom`, no `native_decide`). Every public theorem across all three modules is audited via `#print axioms` to depend on **zero axioms** (`[]`, excluding even `propext`, `Quot.sound`, and `Classical.choice`) and is checked independently by `leanchecker --fresh BiruniMorse`:

- [lean/BiruniMorse/Arith.lean](lean/BiruniMorse/Arith.lean) (**208** public theorems): constructive `Nat`, signed integer `Z`, and rational `Q` arithmetic, ring-normalisation prover, division, absolute value, and order inequalities.
- [lean/BiruniMorse/Biruni.lean](lean/BiruniMorse/Biruni.lean) (**46** public theorems): 1D shadow involution (`biruni1D_product`, `biruni1D_involutive`, `biruni1D_fixed_iff`, `biruni1D_order_reversing`, `biruni1D_pole_no_finite_dual`), 2D stereographic unit-sphere norm and pole-flip equivariance (`stereo_unit_norm`, `biruni2D_meridian_eq_1D`, `biruni2D_pole_flip`, `biruni2D_equator_fixed`, `biruni2D_optics_unit_gnomon`, `optics_cavity_offset_breaks_symmetry`), and 3D `SO(3)` unit-quaternion chart switch (`quat_unit_norm`, `biruni3D_chart_switch_exact`, `biruni3D_involutive`).
- [lean/BiruniMorse/Sylvester.lean](lean/BiruniMorse/Sylvester.lean) (**85** public theorems): quadratic-form congruence invariance (`quadForm_congruence`), constructive homogeneous linear-system kernel witness (`exists_nonzero_kernel`), general $n \times n$ Sylvester's law of inertia (`sylvester_neg_le`, `sylvester_inertia_eq`, `sylvester_inertia_of_congruent_diags`), definiteness and saddle witnesses (`posDef_of_all_pos_diag`, `negDef_of_all_neg_diag`, `saddle_witness_of_neg_diag`), the $2 \times 2$ hyperbolic Lagrange lift (`hyperbolic_2x2_lagrange_lift`), and rational Gershgorin quadratic-form bounds and mixed-sign inertia certification (`quadForm_gershgorin_lower`, `quadForm_gershgorin_upper`, `gershgorin_mixed_sign_inertia`).

Total: **339 / 339** public theorems with zero axioms (`[]`).

## Independent verification and reproduction

Running [check.sh](check.sh) executes the full verification pipeline offline on CPU:

```bash
cd studies/biruni-morse-exact-cert
./check.sh
```

It runs seven checks in sequence:

1. **Python AST hygiene:** confirms zero bare `assert` statements and zero third-party numeric imports across `python/*.py`.
2. **Python three-mode parity:** runs [python/verify_biruni_morse.py](python/verify_biruni_morse.py) under `-I -B`, `-I -O -B`, and `-I -B -W error` with zero bytes on stderr, confirming identical output and SHA-256 verification digest.
3. **Python three-mode mutation suite:** runs [python/test_mutations.py](python/test_mutations.py) across all three Python flags, verifying **28/28** certificate mutations rejected and **10/10** direct API guard checks passed.
4. **Independent C11 `-O3` oracle:** compiles [src/biruni_morse_cert.c](src/biruni_morse_cert.c) (standalone arbitrary-precision integer and rational engine, zero external libraries) with `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` and verifies byte-identical stdout and SHA-256 digest against Python.
5. **C11 ASan/UBSan parity and mutations:** compiles the C11 oracle with `-fsanitize=address,undefined`, verifies byte-identical stdout against Python, and confirms **28/28** certificate mutations are rejected cleanly with zero sanitizer findings.
6. **Lean 4 build, zero-axiom audit, and `leanchecker --fresh`:** builds `BiruniMorse`, verifies all 339 theorems depend on `[]` axioms, and runs `leanchecker --fresh BiruniMorse` when `lake` and `leanchecker` are available (pass `--no-lean` to skip on environments without Lean).
7. **Checksum integrity:** runs `sha256sum -c SHA256SUMS`.

Canonical verification transcript digest:

```text
VERIFICATION_SHA256 c1ee51cf7db05fc308c999a5eaf36a68677fa8a535f2363c27ebc01cf9a19099
```

## What a pass does not show

- That a physical hexapod mount or two-mirror cavity has the exact rational leg lengths or stiffness entries listed in [certificate.json](certificate.json). Those matrices are exact rational models chosen to test near-singular conditioning and interval-box margins.
- That an `UNDECIDED` interval-box verdict proves a singularity exists inside the box; it means the Gershgorin bound around the midpoint congruence is too wide to separate the signs of all diagonal discs, so a tighter box or subdivision is needed.
- That the historical shadow relation in *Amr al-Ẓilāl* was intended as a projective or stereographic coordinate chart. The shared rational involution is a structural equivalence proved here, with explicit physical symmetry-breaking bounds checked separately.
