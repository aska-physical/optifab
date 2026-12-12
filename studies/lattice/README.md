# When one cell hides a buckling mode

Both single-cell optimizers started from a stable truss and finished with **76 unstable
designs in 120 trials**. Doubling the period in each direction caught 21 of those
failures. Even after reoptimizing with all eight parity sectors, 55 of 120 designs
still had a negative mode on the four-cell grid. Both four-phase optimizers released
120 designs with **zero false positives** on that grid.

This is a synthetic model of a supported, pin-jointed truss. Release means positive
rest lengths and strictly positive tangent stiffness for the specified periodic
perturbations. Other wavelengths, free boundaries, member buckling, yield, support
failure and finite-load collapse lie outside the check. The numbers describe this
geometry, target distribution and cost function.

## Design a cell

Run from the repository root with Python 3.10+, NumPy and, for the optional native
backend, a C11 compiler on Linux.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 WEIGHTS=0
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -I -B studies/lattice/design.py studies/lattice/target.json --native
```

In [target.json](target.json) the columns of `frame` are a proper orthonormal material
frame in lab coordinates. The three columns of `loads` are small-signal force probes.
Each matching column of `desired` gives the requested displacement, in the same lab
coordinates. Omit `--native` to use NumPy. The output gives rational stiffnesses
`a`, prestress densities `t` and the incident bars with their rest-to-current length
ratios. The solver exits with an error if convergence or release fails.

In Python, `studies.lattice.inverse.design(Target(frame, loads, desired))` returns
the six Fractions. To check a saved result, parse the six strings with
`Fraction` in `a` then `t` order and pass them to
[`optifab.lattice.release`](../../optifab/lattice.py). The checker needs only the
standard library. Use `optimize` for research trajectories, including the unsafe
controls.

## Mechanics and certificate

A cubic cell of unit pitch has one free joint and three displacement components.
Fixed pins at ±eᵢ/4 remove the translations. Each pair has axial stiffness aᵢ/2
and force density tᵢ/2 **per bar**. Each joint also connects to its neighbors at
±dᵢ, where dᵢ = (1,1,1) − eᵢ, with axial stiffness b = 1/8 and force density
−c tᵢ, c = 1/2. An unprestressed body diagonal d₀ = (1,1,1) with stiffness
b₀ = 1/8 connects the two parity classes of the face links. Count each periodic
link once per cell using its positive offset.

For a Hookean bar of length L, stiffness κ and rest length L₀, force density is
q = κ(1 − L₀/L). The end force is q times the offset. Opposite forces cancel
exactly at **every** free joint for every trial. Pins take reactions and the
period is fixed. Positive rest lengths require −b/c < tᵢ < aᵢ. Changing aᵢ
changes the anchor stiffness, and changing tᵢ sets the rest lengths of an
anchor pair and the associated face links together.

Differentiating the bar force gives the tangent κP + q(I−P), where P projects
onto the offset. Write Eᵢ = eᵢeᵢᵀ, Pᵢ = dᵢdᵢᵀ/2, P₀ = d₀d₀ᵀ/3 and
w(d) = |exp(i k·d) − 1|². In the material frame the two contributions are

```text
K_M = diag(a) + b Σᵢ w(dᵢ) Pᵢ + b₀ w(d₀) P₀
K_G = Σᵢ tᵢ (I − Eᵢ) − c Σᵢ w(dᵢ) tᵢ (I − Pᵢ).
```

The one-site basis makes these blocks real even at quarter turns. At period n
the grid is k = 2π j/n for every triple j in {0,…,n−1}³. The 64 sectors for
n = 4 include mixed signs of π/2, every parity corner and Γ. A link weight
is exactly 0, 2 or 4. The release gate converts the final binary64 coordinates
to exact dyadic rationals, then uses the existing rational LDLᵀ and named
inertia records. If an unpivoted factorization encounters zero, a congruence
pivot distinguishes zero modes from indefinite blocks.

[The independent oracle](supercell.py) stamps each link at both endpoints,
including parallel wrapped links on the doubled grid. The normalized discrete
Fourier map F sends a polarization to a plane wave. Each relative displacement
picks up the factor exp(i k·d) − 1, so H F = F diag(K) for the real-space
tangent H. F is unitary, hence the union of block spectra is the entire
supercell spectrum. Tests also check that identity entry by entry using
integer real and imaginary parts after clearing denominators. A separate
fraction-free block LDLᵀ of H checks the signs independently. For n = 4 it
first checks the two equal halves and splits them by one sum/difference
congruence to limit fill.

**Adversarial witness.** Take aᵢ = 1 and tᵢ = 7/16. Γ has stiffness 15/8.
At parity corners either zero or two face links are active. Two can lower
the minimum to 1 − 2t = 1/8, attained at (π,π,0). At (π/2,π/2,π/2) all
three are active. The vector (1,−1,0) is transverse to the body diagonal
and has eigenvalue 1 + 2b − 3t = −1/16. Its quadratic form is −1/8.
The conjugate sector contributes equally.

| Isotropic (a, t) | 2³ inertia (+, −, 0) | 4³ inertia (+, −, 0) |
|---|---:|---:|
| (1, 1/8) | (24, 0, 0) | (192, 0, 0) |
| (1, 7/16) | (24, 0, 0) | (188, 4, 0) |

## Inverse objective and rotation law

Let Q be the material frame and F and D the force and requested response
matrices. Solve K(0) U = QᵀF and set R = U − QᵀD. The mass model assumes
equal mass per unit anchor stiffness at this fixed geometry. The unchanged
links add a constant. All quantities are nondimensional.

```text
J = 0.012 Σ aᵢ + 0.025 ‖t‖² + ½ ‖R‖²_F
Φ = −mean_k log det K(k)
loss = J + 0.0002 Φ − 0.0002 Σ log[aᵢ (aᵢ − tᵢ) (tᵢ + b/c)].
```

Increasing prestress can supply Γ stiffness while saving anchor mass. Γ sees
no relative motion between cells, so the associated compression penalty in
K_G disappears there. The other sectors expose its cost.

The adjoint solves K(0)ᵀΛ = R. For each parameter the response contribution
to dJ is −tr(Λᵀ dK(0) U), and dΦ = −mean tr(K⁻¹ dK). Each dK follows from
the affine blocks above. The C kernel checks positive LDLᵀ pivots before
taking logs or solving. A positive determinant alone can hide two negative
modes.

All arms use inverse BFGS with Armijo backtracking, a common start aᵢ = 1.5,
tᵢ = 0.2, at most 80 accepted steps and loss-gradient infinity norm ≤ 10⁻⁷.
Only the grid and the initial BFGS metric vary. For lab stiffness A = Q K(0) Qᵀ
and response V = QU, the response differential is −A⁻¹ dA V. In row-major
coordinates its Gauss–Newton metric is A⁻² ⊗ VVᵀ. The Cartesian control
keeps the diagonal in lab coordinates before pulling back to the six variables.
The radial Gram uses the full pullback. With s = diag K(0) and G = ∂s/∂(a,t)
it simplifies to Gᵀ diag(‖Uᵢ,:‖²/sᵢ²) G. Both add the effort Hessian and
0.001 I for conditioning.

Under a common rotation S, (SQ)ᵀSF = QᵀF and likewise for D. Thus the full
metric, gradients, scalar decisions and BFGS updates are invariant in exact
arithmetic. Induction gives the same (a,t) trajectory, with the physical
bar offsets and responses rotated by S. Taking a lab diagonal generally
breaks this identity. This comparison concerns that specific Cartesian
approximation.

## Paired experiment

[Full numerical record](results.json) · [runner](benchmark.py)

The held-out stream uses seed 18427, separate from development and test
streams. Draw independent Haar material and load frames by Gaussian QR.
Scale the three load columns independently by U[0.8,1.2]. Set
D = Q diag(1/s*) Qᵀ F, with one shared U[1.65,2.8] scale times three
independent U[0.85,1.15] factors for s*. Each arm sees the same 120 cases.
All 600 solves converged. For every output the exact signs agree with
direct NumPy eigensolves of both 24 × 24 and 192 × 192 real-space matrices.

| Metric and grid | Fail 2³ | Pass 2³, fail 4³ | Fail 4³ | Median J | Steps total | Median / p95 |
|---|---:|---:|---:|---:|---:|---:|
| Cartesian Γ | 21 | 55 | 76 | 0.0599506035 | 863 | 7 / 11 |
| Gram Γ | 21 | 55 | 76 | 0.0599506033 | 850 | 7 / 11 |
| Cartesian 4³ | 0 | 0 | 0 | 0.0600277317 | 1232 | 10 / 17 |
| Gram 4³ | 0 | 0 | 0 | 0.0600277323 | 1220 | 10 / 17.05 |
| Gram 2³ control | 0 | 55 | 55 | 0.0600235818 | 922 | 7 / 12 |

Both Γ arms failed on 76/120 (63.33%). The 2³ control leaked on 55/120
(45.83%). The smallest real-space eigenvalue among Gram 4³ releases was
0.00223074. The four-phase barrier accounts for the stability gain.
Gram reduced total steps by 13 at Γ and 12 on 4³, with **no median
iteration speedup** and a slightly higher four-phase p95.

For each target subtract Cartesian Γ from Gram 4³, including unstable
baselines. Percentiles use linear interpolation. J excludes the barriers.

| Paired change | Median | p95 |
|---|---:|---:|
| J | +0.0000789097788 | +0.000957592712 |
| Variable mass Σa | +0.110369195 | +0.442315793 |
| Half squared response error | −0.0000742564021 | −0.0000440652804 |

Each target was rotated 24 times (seed 51791), giving 11,520 additional
trajectories across the four main arms. Compare every accepted index,
holding the shorter trajectory at its terminal point, and compare responses
after rotating the reference. Entries are maximum absolute differences.

| Arm | Path J | Final J | Design coordinates | Lab response | Step count gap |
|---|---:|---:|---:|---:|---:|
| Cartesian Γ | 1.221e−2 | 1.042e−8 | 7.762e−1 | 1.388e−1 | 3 |
| Gram Γ | 1.596e−16 | 2.776e−17 | 1.110e−14 | 9.992e−16 | 0 |
| Cartesian 4³ | 2.495e−3 | 8.143e−9 | 2.091e−1 | 3.952e−2 | 11 |
| Gram 4³ | 1.080e−14 | 2.776e−17 | 7.125e−12 | 1.747e−12 | 0 |

## Cost and replay

On a single CPU thread (i9-11900H, Python 3.12.16, NumPy 2.5.5, GCC 16.2.1),
time 20 passes over the 120 final designs for evaluation, then solve all 120
Gram 4³ cases per backend. Timings exclude compilation and include ctypes
overhead. The last row adds the separately timed exact check.

| Operation | C11 designs/s | C11 ms/design | NumPy designs/s | NumPy ms/design |
|---|---:|---:|---:|---:|
| Blocks, barrier and gradient | 111899.6 | 0.008937 | 12430.0 | 0.080451 |
| Optimization | 1014.4 | 0.985782 | 535.9 | 1.866127 |
| Optimization plus release | 246.7 | 4.052964 | 205.7 | 4.860404 |

Evaluation was 9.00× faster, optimization 1.89× and optimization with
release 1.20×. These are local wall times. The benchmark used 52,292 KiB
peak RSS and 16.86 s. The verifier, all 44 tests in three modes, sanitizer
harness and benchmark together took 31.29 s with peak child RSS 94,140 KiB.

```bash
python3 -I -B -m unittest discover -s tests -p 'test_lattice*.py'
python3 -I -O -B -m unittest discover -s tests -p 'test_lattice*.py'
python3 -I -B -W error -m unittest discover -s tests -p 'test_lattice*.py'
python3 -I -B studies/lattice/benchmark.py
tmp=$(mktemp -d)
cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -fno-omit-frame-pointer -no-pie \
  -fsanitize=address,undefined -fno-sanitize-recover=all tests/lattice_sanitize.c \
  -lm -o "$tmp/lattice"
"$tmp/lattice"
```

The [kernel and optimizer tests](../../tests/test_lattice.py) check 12 random
designs on all three grids. Maximum absolute kernel discrepancy was 8.89e−16
or less. Central differences at step 5e−6 gave maximum relative gradient
errors of 1.16e−10 for J, 8.03e−11 for Φ and 1.75e−10 for the combined loss.
The [supercell tests](../../tests/test_lattice_supercell.py) require both
unitary block and sorted spectrum errors below 1e−12, alongside the exact
witness checks. The runner compares all failure and release counts with the
saved record and requires median objectives to agree within 1e−8. Machine
timings and rounding can vary across systems.
