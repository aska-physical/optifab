<!-- SPDX-License-Identifier: Apache-2.0 -->
# `Caelis-NeDO`: Exact $SO(3)$-Equivariant 1-Hop SPD Preconditioner for 3D Elastodynamics

A strictly add-only receiving-side study module leaving `verify.py`, `loop.py`, `formal/`, `results/`, and `docs/` untouched. It isolates why a shared-$r_k$ secant preconditioner with 1-hop graph smoothing works without explicit stiffness assembly—and why a Cartesian implementation breaks down as soon as a 3D elastodynamic mesh rotates out of canonical axes—then repairs the geometry from first principles in zero-dependency Python stdlib.

## What Breaks in a Cartesian Secant Preconditioner, and How the Braid Fixes It

Dividing both the current gradient $g^{(k)}$ and the previous gradient $g^{(k-1)}$ by the **same** free-vertex RMS $r_k$ cancels $r_k$ identically in any secant curvature ratio, giving exact 0-homogeneity across $10^{12}\times$ global stiffness rescaling, while a 1-hop graph smoother lifts soft-mode energy removal over diagonal Jacobi. This shared-$r_k$ secant and 1-hop smoothing insight is cleanly attributed to **NeDO** (*Neural Deformable Optimizer*, Jingyu Zhou et al., [`zhojyu/nedo`](https://github.com/zhojyu/nedo), `Apache-2.0`); all code here is an original clean-room implementation with zero upstream source or checkpoint weights copied.

In Cartesian coordinates, however, coordinate-wise soft-clipping, three-axis step scaling $(s_x, s_y, s_z)$, scalar diagonal preconditioning, and a single global `free_rms` introduce four concrete failure modes:

1. **$SO(3)$ Equivariance Break (`~35.5%` planar / `~57.0%` 3D Haar defect):** Coordinate-wise `10 * tanh(v/10)` and axis-aligned scaling are frame-dependent, so rotating an anisotropic 3D truss degrades both step equivariance and PCG convergence.
2. **Cross-Component `free_rms` Spike Coupling (`1000×` suppression):** Pooling disconnected bodies into one global RMS lets a $10^4\times$ stiffness spike on 1% of vertices inflate the shared denominator by $\sqrt{100000099/100} \approx 1000.0\times$, crushing unrelated components.
3. **Equilibrium & Boundary Hygiene:** Non-odd coordinate transforms fail $g = 0 \implies \Delta x = 0$, stale inter-step scale carries across inertial jumps, and coupled body steppers can drop exponential damping (`exp(-gamma * dt)`) or pin targets.

`CaelisSO3Preconditioner` closes each catch algebraically:

- **Exact $SO(3)$-Equivariant 1-Hop SPD Operator:** For each edge $(i,j)$ with unit direction $u_{ij} = (x_j - x_i)/\|x_j - x_i\|_2$, build the $3 \times 3$ spherical-frame block $B_{ij}(X) = \alpha_{ij} u_{ij} u_{ij}^T + \beta_{ij}(I_3 - u_{ij} u_{ij}^T) \succeq 0$, vertex SPD block $D_i(X) = \frac{m_i}{\Delta t^2} I_3 + \sum_{j \in \mathcal{N}(i)} B_{ij}(X)$ (including free-pinned boundary edges in $D_i$ only), and symmetric 1-hop Neumann preconditioner
  $$M(X) = P_{\mathrm{free}}\, D(X)^{-1}\bigl(D(X) + A_\omega(X)\bigr) D(X)^{-1}\, P_{\mathrm{free}}, \qquad (A_\omega)_{ij} = \omega_{ij} B_{ij}(X).$$
  For any per-edge weights $\omega_{ij} \in [0, 1]$, an exact edge-wise sum-of-squares decomposition guarantees strict symmetric positive-definiteness on the free subspace:
  $$w^T(D + A_\omega) w = \sum_{i \in \mathcal{F}} \frac{m_i}{\Delta t^2}\|w_i\|^2 + \sum_{\text{free-free}} \Bigl[(1-\omega_{ij})(w_i^T B_{ij} w_i + w_j^T B_{ij} w_j) + \omega_{ij}(w_i+w_j)^T B_{ij}(w_i+w_j)\Bigr] + \sum_{\text{free-pin}} w_i^T B_{ij} w_i > 0.$$
- **3-Body `Caelis` Cayley Star-Wedge Gating:** Because the three edges of a closed triangle are coplanar ($\det G \equiv 0$ identically), the gate evaluates the 3-body Cayley-Menger spherical Gram determinant $\det G(u_{ij}, u_{ik}, u_{il}) = \langle u_{ij}, u_{ik} \times u_{il} \rangle^2 \in [0, 1]$ on non-coplanar 3D incident star triads alongside pairwise angular quality $1 - g^2$, keeping $\omega_{ij} = \omega_0 \psi_{ij} \in (0, 1]$ strictly $SO(3)$-invariant.
- **Per-Component Shared-$r_k$ Secant Calibration & `DetReduce` Sums:** Connected free-vertex components maintain independent RMS scales and positive Rayleigh secant calibration $\sigma_c = \frac{s_{\mathrm{scale},c}}{r_{k,c}} \frac{\langle \hat{s}_c, \Delta \hat{g}_c \rangle}{\langle \Delta \hat{g}_c, M_c \Delta \hat{g}_c \rangle}$ guarded by a 0-homogeneous relative curvature threshold, with 52-bit dyadic fixed-point integer reductions giving 0-ULP permutation invariance.
- **Radial Soft-Clip & Damped/Pinned Stepping:** Nonlinear secant updates use $\sigma_{\mathrm{rad}}(v) = c \tanh(\|v\|/c)\, v/\|v\|$ ($\sigma_{\mathrm{rad}}(0) = 0$), and `ElastodynamicSystem.inertial_target` preserves exponential velocity damping and co-rotated pin targets identically.

## Verified Results & Honest Operating Boundaries

All checks below ran CPU-only with zero bare `assert` statements and bit-identical output across `-I -B`, `-I -O -B`, and `-I -B -W error`:

- **Exact-$\mathbb{Q}$ & Symbolic Closure:** `0/1` $SO(3)$ equivariance and quadratic-form residual across rational Euler–Rodrigues quaternions; `0/1` 3-body Cayley invariance and coplanar vanishing; exact $10^{12}\times$ shared-$r_k$ scale invariance (`2.65e-16` in float64) versus explicit split-$r_k$ divergence; exact `6x6` Sylvester leading principal minors strictly positive (`min_1 = 154/3`, `det = 94057731853637/140625`).
- **$SO(3)$ Equivariance (`120` stdlib / `128` independent Haar rotations):** Max relative operator error **`4.81e-16`** (stdlib) / **`8.10e-16`** (independent NumPy/SciPy), quadratic-form error **`3.79e-16`**, and radial secant error **`5.58e-16`**, versus **`35.49%`–`56.96%`** for the Cartesian baseline. Condition number and 1-hop soft-mode lift (`1.3783×`) drift by `<= 6.15e-14` across all `128` orientations, and rotated 3D truss PCG iteration counts are strictly constant (`11` iters on `10/10` rotations).
- **Rotated Multi-Seed Krylov/PCG & Matched Nulls (`12` seeds each, stiff regime $\chi = k_{\mathrm{tr}}\Delta t^2/m = 25$):**
  - `1000×` anisotropy: `Caelis-NeDO` mean $\kappa = 258.7$ (`55.3` iters, **`1.83×`** soft-mode lift vs Jacobi, **`1.40×`** pure 1-hop vs 3×3 block Jacobi) vs unpreconditioned CG (`2059.8`, `110.5`), diagonal Jacobi (`1329.3`, `100.3`), rotated Cartesian NeDO (`663.0`, `85.1`), randomized-frame null (`27,784`, `172.0`), and shuffled-topology null (`501,757`, `270.6`).
  - `100×` anisotropy: $\kappa = 144.8$ (`49.0` iters, **`1.81×`** vs Jacobi) vs CG (`1110.1`, `102.5`), Jacobi (`822.7`, `95.1`), rotated Cartesian NeDO (`417.7`, `79.0`).
  - `10×` anisotropy: $\kappa = 44.9$ (`30.8` iters, **`1.32×`** vs Jacobi) vs CG (`254.6`, `62.3`), Jacobi (`201.8`, `57.8`), rotated Cartesian NeDO (`104.0`, `43.6`).
- **Scope & Limitations (Honest Boundaries):** These are exact-$\mathbb{Q}$ and synthetic 3D elastodynamic mesh operators, not physical plant hardware measurements. Most of the `4.5×–8×` condition-number reduction comes from the $SO(3)$-equivariant $3\times 3$ spherical frame and 1-hop graph topology; the 3-body Cayley gate ordering adds a consistent `~2%–4%` conditioning improvement over permuting the same gate weights across edges (`258.7` vs `270.1` at `1000×`). In strongly mass-dominated time steps ($k \Delta t^2 / m \ll 1$), Jacobi already removes most mode energy in one step, and on strongly asymmetric $T = D^{-1}A$ spectra (`spec(T) = {-0.9, +0.1}`), $\omega = 1.0$ degrades conditioning (`5.21` vs `2.11` Jacobi) while $\omega = 0.85$ hedges safely (`2.19`).

Every algebraic identity (Euler–Rodrigues $SO(3)$ orthogonality and determinant, 3-body Cayley Gram determinant = triple-product square, $SO(3)$ edge-block equivariance, universal finite-graph 1-hop SPD sum-of-squares, shared-$r_k$ and Rayleigh secant homogeneity, and cross-component decoupling) has a kernel-checked Pure-`Init` Lean `4.36.0` companion (`NedoCaelisPrecond`, `158/158 []` zero-axiom public theorems, `leanchecker --fresh` exit `0`) staged for [`Foundation-0/ground0`](https://github.com/Foundation-0/ground0).

## Reproduce & Verify

```bash
python3 -I -B studies/nedo-caelis-precond/caelis_nedo_precond.py --standalone --json | cmp -s - studies/nedo-caelis-precond/caelis_nedo_precond_certificate.json
python3 -I -O -B studies/nedo-caelis-precond/caelis_nedo_precond.py --check studies/nedo-caelis-precond/caelis_nedo_precond_certificate.json
python3 -I -B -W error studies/nedo-caelis-precond/test_caelis_nedo_precond_r5.py -v
```
