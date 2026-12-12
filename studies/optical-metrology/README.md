# Interferometric phase and mirror alignment

The two C11 kernels estimate a wavefront from a wrapped sensor frame and a proper
rotation from paired directions. The experiments below use modelled exposures and
mirror normals. They do not establish performance on a manufactured instrument.

## Build and replay

Use Linux, a C11 compiler, make and Python 3.12. Only the studies and tests need
SciPy. The binding uses NumPy and ctypes. From the repository root run

```sh
export CUDA_VISIBLE_DEVICES="" WEIGHTS=0 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -m pip install numpy==2.2.6 scipy==1.15.3
make -C optifab/optics all sanitise
python -I -B -m unittest discover -s tests/optics
python -I -O -B -m unittest discover -s tests/optics
python -I -B -W error -m unittest discover -s tests/optics
python -I -B -W error studies/optical-metrology/phase.py --json phase.json
python -I -B -W error studies/optical-metrology/rotation.py --json rotation.json
```

```python
from optifab.optics import align, blend, unwrap

fit = unwrap(wrapped_radians, pupil_mask, tolerance=0.04)
rotation, chart = align(reference_rays, measured_rays, huber=0.0015)
local_frame = blend(left_frame, right_frame, signed_distance, half_width)
```

Choose the residual limits from detector noise and calibration data. The values
above belong to these experiments. See [phase.h](../../optifab/optics/phase.h)
and [alignment.h](../../optifab/optics/alignment.h) for buffer and error contracts.

## Recovering a pupil

Use a rectangular array at least five samples along each axis. The aperture selects
active pixels, including any dead readings marked NaN. With principal radians
$Y=G-2\pi Z+E$, the sign convention adds $2\pi Z$ to a reading. The centre value of
$G$ lies in $(-\pi,\pi]$ because the absolute fringe order needs an external reference.
For normal incidence in reflection, surface height relative to the reference is
$\lambda G/(4\pi)$. The return values are smooth phase, signed 32-bit orders and
a rejection mask. At a rejected pixel the order is an inference from the surface.

The 15 monomials through total degree four span the corresponding Zernike modes.
On a full grid, collecting powers of x gives five outer products at most. The
aperture restricts where this low-rank model is fitted. The masked array itself
can have higher rank.

1. Withhold minority constant 2×2 plateaux as possible saturation. Recheck those
   readings at the end. Initialise slopes with local circular medians of parallel
   chords. Fit both edge directions to differences of the same polynomial, so
   every discrete loop sums to zero. Grow the fit outwards and reweight circular
   residuals to suppress damaged edges.
2. Estimate piston from phasors. Subtract the nearest integer turns and refit
   the inliers. Tolerance below π makes the integer lift unique **given a fit**.
   If the first fit lacks rank or support, try a full-pupil fit seeded by wrapped
   second differences. The mixed derivative uses a small-curvature prior modulo
   π to suppress alternating half-turn faults.
3. Reject a frame if more than a quarter of the active pixels disagree or are
   missing, rounding the budget to the nearest pixel. Python raises
   `NoConsensus` with a diagnostic candidate. Rank failures raise `ValueError`.
   Neither result authorises a measurement. The fixed number of sweeps costs
   linear time and two double arrays of temporary storage.

The [independent decoder](../../tests/optics/phase_oracle.py) works in rational
turns. It extrapolates five-sample windows by vanishing fifth differences,
repairs erasures along the other axis and lifts from the centre gauge. In the
corrupted fixtures, integer numerators modulo 65537 form a prime-field code.
Two different quartics can agree at only four abscissae, so more than
$(n+4)/2$ matches identify a unique word. The decoder needs enough clean windows.
The clean fixture is dyadic. Tests compare every field sample, support bit and
order on three 25×25 grids, including 156 faults each in the sparse and dust cases.
Only the differential test converts turns to floating-point radians for C.

**Limits.** A ramp of 1.25π per pixel has the same readings as one of −0.75π.
Even slopes below π cannot ensure arbitrary 25% correction. In turns, take
$G_\pm=\pm(i+j)/4$ on a 16×16 grid. They agree modulo one on even diagonals.
Use the positive ramp except on diagonals with $i+j=1\pmod 4$, where the negative
ramp supplies the data. Each explanation needs exactly 64 bad pixels. No decoder
can always choose correctly. A separate regression places half-turn faults on
every fourth diagonal of a steep 64×64 pupil. A wrong lift fits just over half
the samples and the support check refuses it.

## Phase measurements

[phase.py](phase.py) uses four quadrature exposures, Poisson photoelectron counts
with mean $32000+24000\cos(G+\delta)$ and a 12-bit ADC at 16 electrons per count.
Each circular pupil combines piston, tilt, defocus, astigmatism, coma, trefoil
and spherical aberration. Peak-to-valley ranges are 4π, 8π, 12π and 16π.
For each size, pattern and rate, three independent draws at each range give
12 frames. Every method gets identical data within a frame. Pupils are redrawn
between rates. Uniformly selected faults mix stuck zeros and uniform phase spikes
equally in expectation. Overlapping 3×3 dropouts give zero readings, clipping
the last patch to the budget. Constant plateaux are a useful cue in this case.

Itoh follows the central column then each row. The least-squares method solves
the masked Neumann graph Laplacian with a rectangular DCT inverse as a
preconditioner. This avoids inventing data outside the disc. The median variant
first filters sine and cosine separately on 3×3 neighbourhoods. Poisson fixes
its free piston from measured phasors. Scoring removes one integer piston from
each estimate using the median error. No other truth enters the fits.

Each cell gives **RMSE in radians / tear % / correct orders % / ms per frame /
frames per second**. Average MSE and rates over frames before taking the square
root or converting to percentages. A tear means absolute error at least π.
Tears and MSE cover the entire pupil, including holes. Orders compare against
the nearest lift of the noisy reading on undamaged pixels only. The 0% row
still includes shot noise and steep edges. Across all rates 45 of 240 pupils
had at least one true step of π or more. Times include the Python call after
warm-up on one i9-11900H core with GCC 16.2 and the versions above.

| Faults | Itoh | Poisson | Median + Poisson | Quartic |
|---|---|---|---|---|
| 0% | 1.0496 / 0.527 / 99.473 / 0.327 / 3057.7 | 1.3347 / 1.052 / 98.949 / 4.390 / 227.8 | 1.7913 / 3.330 / 96.670 / 5.981 / 167.2 | 0.00027355 / 0.000 / 100.000 / 10.707 / 93.4 |
| 5% | 2.3799 / 10.984 / 89.310 / 0.349 / 2866.1 | 1.4145 / 1.237 / 98.850 / 4.757 / 210.2 | 2.0539 / 3.681 / 96.358 / 6.462 / 154.8 | 0.00028775 / 0.000 / 100.000 / 12.624 / 79.2 |
| 10% | 3.5576 / 21.260 / 79.254 / 0.317 / 3153.3 | 2.4086 / 7.971 / 92.370 / 4.321 / 231.4 | 2.7255 / 6.421 / 93.661 / 6.330 / 158.0 | 0.00029029 / 0.000 / 100.000 / 10.431 / 95.9 |
| 15% | 4.4197 / 32.878 / 67.639 / 0.331 / 3024.7 | 2.5103 / 12.202 / 88.371 / 4.475 / 223.5 | 2.8561 / 9.279 / 90.913 / 6.533 / 153.1 | 0.00030814 / 0.000 / 100.000 / 12.978 / 77.1 |
| 25% | 5.1541 / 40.193 / 60.686 / 0.328 / 3049.9 | 3.1548 / 22.185 / 78.551 / 4.361 / 229.3 | 3.2501 / 15.271 / 84.886 / 6.558 / 152.5 | 0.00032488 / 0.000 / 100.000 / 9.547 / 104.7 |

The fit accepted all 240 model frames. Across damaged frames it flagged 98.70%
of planted faults with no clean pixels flagged. A spike within 0.04 rad of the
true value can escape detection. All 240 matched permutations of surviving
readings and all 240 fresh exposures with an added 0.35 rad sinusoidal tool ripple
were refused. The JSON includes diagnostic errors even on refusal. Permuted
order scores measure overlap with the original labels. The ripple shows the cost
of restricting the reconstruction to low-order aberrations.

<details>
<summary>Results by sensor width, fault pattern and rate, in the same units</summary>

| Pupil | Itoh | Poisson | Median + Poisson | Quartic |
|---|---|---|---|---|
| 64-iid-0% | 0.8973 / 0.842 / 99.158 / 0.184 / 5444.3 | 1.6271 / 2.280 / 97.723 / 2.116 / 472.6 | 2.3426 / 8.034 / 91.961 / 2.879 / 347.3 | 0.00034634 / 0.000 / 100.000 / 4.224 / 236.7 |
| 64-iid-5% | 2.8403 / 15.479 / 84.724 / 0.197 / 5077.2 | 1.7673 / 2.747 / 97.316 / 2.219 / 450.6 | 2.3129 / 5.292 / 94.710 / 2.983 / 335.2 | 0.00035749 / 0.000 / 100.000 / 4.300 / 232.6 |
| 64-iid-10% | 3.686 / 24.166 / 76.216 / 0.199 / 5024.1 | 2.298 / 8.310 / 92.063 / 2.095 / 477.4 | 2.4499 / 4.234 / 95.757 / 3.110 / 321.5 | 0.0003859 / 0.000 / 100.000 / 4.328 / 231.0 |
| 64-iid-15% | 5.0502 / 38.786 / 61.704 / 0.197 / 5066.6 | 3.4158 / 17.908 / 82.659 / 2.176 / 459.5 | 3.4862 / 7.308 / 92.730 / 3.253 / 307.4 | 0.0003915 / 0.000 / 100.000 / 4.508 / 221.8 |
| 64-iid-25% | 5.4259 / 42.516 / 58.468 / 0.201 / 4970.9 | 3.5263 / 27.163 / 73.830 / 2.146 / 466.0 | 3.303 / 10.282 / 89.801 / 3.248 / 307.9 | 0.00040131 / 0.000 / 100.000 / 4.359 / 229.4 |
| 64-cluster-0% | 1.8978 / 1.265 / 98.735 / 0.224 / 4459.9 | 2.1162 / 1.928 / 98.072 / 2.114 / 473.1 | 2.6141 / 4.680 / 95.325 / 2.824 / 354.2 | 0.0003443 / 0.000 / 100.000 / 4.236 / 236.1 |
| 64-cluster-5% | 1.7209 / 4.864 / 95.634 / 0.204 / 4898.3 | 1.5606 / 1.025 / 99.035 / 2.136 / 468.2 | 2.4006 / 6.134 / 93.935 / 2.832 / 353.0 | 0.00036933 / 0.000 / 100.000 / 3.990 / 250.6 |
| 64-cluster-10% | 3.752 / 15.422 / 85.313 / 0.195 / 5123.5 | 3.6099 / 12.957 / 87.229 / 2.172 / 460.4 | 4.3629 / 16.158 / 83.930 / 2.806 / 356.4 | 0.00035181 / 0.000 / 100.000 / 3.823 / 261.6 |
| 64-cluster-15% | 3.8501 / 29.551 / 71.228 / 0.206 / 4863.4 | 2.421 / 10.288 / 90.081 / 2.251 / 444.3 | 3.5928 / 14.860 / 85.420 / 2.864 / 349.2 | 0.00039594 / 0.000 / 100.000 / 3.540 / 282.5 |
| 64-cluster-25% | 4.7451 / 36.067 / 65.228 / 0.188 / 5321.1 | 3.2804 / 22.643 / 77.681 / 2.183 / 458.2 | 4.0376 / 27.311 / 72.949 / 3.015 / 331.7 | 0.00041589 / 0.000 / 100.000 / 3.143 / 318.1 |
| 128-iid-0% | 0.0052725 / 0.000 / 100.000 / 0.455 / 2196.3 | 0.0052725 / 0.000 / 100.000 / 6.606 / 151.4 | 0.38231 / 0.289 / 99.711 / 9.224 / 108.4 | 0.00016566 / 0.000 / 100.000 / 17.377 / 57.5 |
| 128-iid-5% | 2.6418 / 13.292 / 86.872 / 0.490 / 2042.2 | 1.4041 / 0.981 / 99.183 / 6.943 / 144.0 | 1.9481 / 1.957 / 98.054 / 10.287 / 97.2 | 0.00018621 / 0.000 / 100.000 / 25.824 / 38.7 |
| 128-iid-10% | 3.628 / 24.225 / 76.151 / 0.424 / 2358.1 | 1.8225 / 7.286 / 93.269 / 6.482 / 154.3 | 1.4866 / 1.560 / 98.426 / 9.965 / 100.3 | 0.00017383 / 0.000 / 100.000 / 17.199 / 58.1 |
| 128-iid-15% | 4.7729 / 35.810 / 64.519 / 0.450 / 2224.7 | 2.1196 / 11.715 / 89.194 / 6.526 / 153.2 | 1.0533 / 1.080 / 98.913 / 10.036 / 99.6 | 0.00019071 / 0.000 / 100.000 / 17.264 / 57.9 |
| 128-iid-25% | 6.3068 / 55.487 / 44.793 / 0.459 / 2178.5 | 3.3268 / 25.551 / 75.466 / 6.242 / 160.2 | 1.5217 / 2.631 / 97.439 / 10.323 / 96.9 | 0.00021234 / 0.000 / 100.000 / 17.620 / 56.8 |
| 128-cluster-0% | 0.0052636 / 0.000 / 100.000 / 0.445 / 2247.3 | 0.0052636 / 0.000 / 100.000 / 6.724 / 148.7 | 0.60579 / 0.317 / 99.683 / 8.995 / 111.2 | 0.00018267 / 0.000 / 100.000 / 16.989 / 58.9 |
| 128-cluster-5% | 2.1557 / 10.299 / 90.011 / 0.505 / 1980.8 | 0.68799 / 0.194 / 99.865 / 7.730 / 129.4 | 1.4023 / 1.340 / 98.734 / 9.745 / 102.6 | 0.00017977 / 0.000 / 100.000 / 16.381 / 61.0 |
| 128-cluster-10% | 3.1306 / 21.227 / 79.337 / 0.450 / 2221.1 | 1.254 / 3.330 / 96.920 / 6.534 / 153.0 | 1.5704 / 3.732 / 96.530 / 9.439 / 105.9 | 0.00018485 / 0.000 / 100.000 / 16.373 / 61.1 |
| 128-cluster-15% | 3.8767 / 27.365 / 73.103 / 0.470 / 2127.8 | 1.7845 / 8.897 / 91.548 / 6.947 / 144.0 | 2.5414 / 13.869 / 86.592 / 9.980 / 100.2 | 0.00018271 / 0.000 / 100.000 / 26.601 / 37.6 |
| 128-cluster-25% | 3.8114 / 26.703 / 74.257 / 0.463 / 2158.1 | 2.3556 / 13.382 / 87.227 / 6.874 / 145.5 | 3.5673 / 20.858 / 79.354 / 9.645 / 103.7 | 0.00020754 / 0.000 / 100.000 / 13.064 / 76.5 |

</details>

## Mirror calibration

Rows of the input matrices are paired, oriented unit vectors. The output acts
on a column vector as $Rx$. For weights $w_i$ and $B=\sum_i w_i y_i x_i^T$,
maximising $\mathrm{tr}(R^TB)$ on rotations is equivalent to maximising
$q^TKq$ on unit quaternions. The [kernel](../../optifab/optics/alignment.c)
forms the symmetric 4×4 matrix $K$ by collecting the coefficients of this quadratic.

The semidefinite problem maximises $\mathrm{tr}(KP)$ subject to $P\succeq0$
and $\mathrm{tr}(P)=1$. A top eigenvector gives $P=qq^T$, attaining the dual
bound $\lambda_\max(K)$. Near the axis, a 3×3 positive definite block and
a vanishing scalar Schur complement of $\lambda I-K$ suffice to certify a
maximiser in exact arithmetic. The code tests the residual at machine precision
and falls back to a symmetric Jacobi solve. A relative eigengap at or below
$10^{-12}$ of total weight is refused. Nearly collinear rays lose precision
before that cutoff. Optional Huber reweighting solves up to twelve further
weighted problems. The SDP argument applies to each solve separately.

The [rational checks](../../tests/optics/rotation_oracle.py) independently
factor the chord loss as a sum of squares and check a zero duality gap on clean
poses. They invert the Cayley map by determinants and check orthogonality,
positive chirality and every triple minor of the fitted ray Gram matrix.
For $G=\hat X\hat X^T$, $\det G_{I,I}=\det(\hat X_I)^2\ge0$ for each triple.
A reflection also preserves this Gram matrix, hence the separate chirality test.

### Coordinate singularity

A single Cayley chart uses $(I-R)(I+R)^{-1}$. Every half-turn has eigenvalues
$1,-1,-1$ and is excluded. Its unoriented axis ranges over the two-dimensional
projective plane inside three-dimensional SO(3). Two fixed centres cannot cover
the group either. In quaternion coordinates a unit vector perpendicular to both
centres lies on both cuts.

The two branches use **four possible centres**. For trace above −1/2 use the
identity. Otherwise left-multiply by a half-turn about the largest diagonal
entry, breaking ties in x, y, z order. Undo that shift after reconstruction.
The primary squared quaternion pivot is $(1+\mathrm{tr}R)/4>1/8$.
The largest shifted squared pivot is at least $(3-\mathrm{tr}R)/12\ge7/24$.
For the active Cayley skew matrix $S=[v]_\times$, the singular values of
$I+S$ are $1,\sqrt{1+|v|^2},\sqrt{1+|v|^2}$. Its condition number equals the
reciprocal absolute pivot, hence is below $\sqrt{8}$. A bound of $\sqrt{3}$
fails already at $v=(2,0,0)$, with trace −1/5 and condition number $\sqrt{5}$.
The reconstructed rotation agrees across chart switches in exact arithmetic.

[rotation.py](rotation.py) fits twelve rays on 1,024 poses each near identity,
Haar-distributed, within 10⁻⁶ rad of π and exactly at π, plus 512 straddling
the trace switch. Maximum Frobenius error across the 4,608 fits was 1.770×10⁻¹⁵,
and maximum geodesic error by atan2 was 1.213×10⁻¹⁵ rad. Direct single-chart
inversion refused 610 exact half-turns and had a maximum returned Frobenius
error of 2.828 in that group.

Median time over ten alternating batches of 8,192 near-axis poses, comparing
`align_batch` with vectorised proper Kabsch via NumPy SVD on the same observations,
includes the Python call. These are implementation timings for least squares.

| Rays | C ns/pose | Kabsch ns/pose | Ratio |
|---|---:|---:|---:|
| Orthonormal triad | 54.8 | 1815.5 | 33.1× |
| Twelve oblique | 105.6 | 2543.0 | 24.1× |
| Twelve oblique, component noise σ = 0.0005 | 129.4 | 2507.1 | 19.4× |

### The physical crease

Two distinct rigid rotations cannot agree along an entire plane. Their relative
rotation would fix two independent directions and their cross product, forcing
identity. For a relative angle θ the jump on a unit ray at angle α from its
axis is $2|\sin(\theta/2)\sin\alpha|$. This explains why a common axis leaves
an off-axis jump even far from the Cayley cut.

The bifocal replay fits opposite y tilts to 600 perturbed normals. Across a
band of half-width $h$, `blend` interpolates from identity to the relative
quaternion with weight $u^2(3-2u)$, $u=(1+d/h)/2$, and normalises. The short
arc keeps the interpolant nonzero. At a relative half-turn the largest axis
component is chosen positive. This gives a continuously differentiable field
in signed distance for **fixed** frames. The shortest path can switch if the
endpoints themselves move through a relative half-turn.

The jump below is the maximum chord over 41 seam directions sampled on opposite
sides at $d=\pm10^{-15}$. The baseline uses the same base fit and 1 mrad tilt
grid. Width is in units of the x component of the incident unit normal.

| Model | Observed chord RMS | Seam jump | Normals inside band |
|---|---:|---:|---:|
| Global Kabsch | 0.209350 | 0 | — |
| Hard split | 0.010209 | 0.474433 | 0 |
| h = 0.01 | 0.016422 | 7.22×10⁻¹⁴ | 14 |
| h = 0.05 | 0.033627 | 1.45×10⁻¹⁴ | 47 |
| h = 0.20 | 0.056613 | 3.67×10⁻¹⁵ | 155 |

The narrowest band retains a 12.75× RMS advantage over the global fit. Continuity
costs accuracy inside the band because the prescribed target itself has a jump.

### Noisy chains and controls

Each of 256 chains has four mirrors. Each pose uses twelve rays with independent
component noise σ = 0.0005 followed by normalisation. In the spike arm, two
rays per mirror receive additional σ = 0.05 noise. The matched null permutes
these observations within each mirror. The Huber threshold is 0.0015 in chord
distance. Cells give **pose RMS / reflected exit-ray RMS**, both in radians.

| Measurements | Kabsch | Split | Huber |
|---|---:|---:|---:|
| Gaussian | 0.0003211 / 0.0008297 | 0.0003821 / 0.0010023 | 0.0003211 / 0.0008295 |
| Spiked | 0.012698 / 0.032910 | 0.015103 / 0.041596 | 0.000496 / 0.001284 |
| Permuted | 1.8563 / 1.3797 | 1.8866 / 1.4979 | 1.7955 / 1.3861 |

Reweighting helps on spiked rays. Under Gaussian noise its errors are close to
Kabsch. On the permuted control the Huber exit error exceeds Kabsch. There is
no uniform dominance when correspondence information is lost.
