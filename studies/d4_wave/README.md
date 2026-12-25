# OptiFab-D4-Wave

OptiFab D4 Wave simulates light and sound on a two-dimensional square grid. It uses those simulations to design silicon waveguide bends and splitters, and to compare ways of focusing ultrasound through layers of tissue. All calculations run on a CPU.

## Why nine points

A wave on a square grid can travel at different numerical speeds along an axis and along a diagonal. The five-point formula uses only the four neighbours that share an edge. The nine-point formula also uses the four diagonals, with weights of $2/3$ on the edges, $1/6$ on the diagonals and $-10/3$ at the centre, all divided by the squared grid spacing.

Those weights are unchanged by the rotations and reflections of a square, the group $D_4$. Exact rational arithmetic establishes that this is the unique Laplacian on a $3 \times 3$ grid whose symbol is independent of direction through degree four. This fixes the axial-to-diagonal ratio at $4:1$. With degree-six isotropy imposed, only multiples of the centre value survive.

The leading error of the raw nine-point formula still shifts the wave speed. Its direction-independent form makes it possible to cancel that term in a uniform medium. The table names distinguish the original formula from these corrections.

| Scheme | What it does |
| :--- | :--- |
| `5pt` | Standard five-point formula in frequency or time |
| `5pt-tuned` | Five-point frequency control with a correction for the mean phase error across angles |
| `9pt-D4` | Raw nine-point formula in frequency or time |
| `9pt-D4-Helmholtz` | Nine-point frequency solve with a local correction to the squared wavenumber |
| `9pt-D4-M` | Nine-point frequency solve that applies a neighbour average to the material and source terms |
| `9pt-D4-LW` | Two passes of the nine-point formula to cancel the leading space and time errors in a uniform medium |

## How the grid changes phase

PPW means grid points per wavelength. The first table comes from numerical roots of the grid equations in a uniform medium. Phase is measured over 20 wavelengths and sampled at one-degree intervals from 0° to 45°. Time stepping uses 98% of its scheme's uniform-grid limit on $c\,dt/h$.

Timings are process CPU seconds from one host. Some of the large-grid runs shared the host with other benchmark cases.

<!-- table:required -->

| domain | scheme | PPW for 1° | PPW for 10° | spacing vs five-point at 1° |
| :--- | ---: | ---: | ---: | ---: |
| frequency | `5pt` | 108.8 | 34.5 | 1.00x |
| frequency | `5pt-tuned` | 54.5 | 17.3 | 2.00x |
| frequency | `9pt-D4` | 108.8 | 34.5 | 1.00x |
| frequency | `9pt-D4-Helmholtz` | 12.5 | 7.1 | 8.73x |
| frequency | `9pt-D4-M` | 12.4 | 7.0 | 8.78x |
| time | `5pt` | 78.5 | 24.9 | 1.00x |
| time | `9pt-D4` | 57.6 | 18.3 | 1.36x |
| time | `9pt-D4-LW` | 11.9 | 6.7 | 6.61x |
| frequency | 4th-order cross (context) | 15.7 | 8.8 | 6.91x |

<!-- end -->

At 10 PPW in the frequency equation, the angular spread in numerical speed is 0.8592 percentage points for the five-point formula and 0.0119 for the raw nine-point formula. Their worst phase errors are both 124.03° over 20 wavelengths. The local frequency correction reduces that worst error to 2.47°. [Angular dispersion data](results/bench1_table.json)

The next tables use a point source and compare phase near 3 and 23 wavelengths with the analytic outgoing wave. They include an absorbing boundary, so their phase errors also reflect the finite box. Time stepping lists the memory in the main field arrays. Frequency solves list estimated storage for the sparse factors at the grid sizes that were run.

<details>
<summary>Point-source measurements</summary>

<!-- table:time_cost -->

| scheme | PPW | measured worst phase (°) | CPU s | MB | ns / cell / step |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `9pt-D4-LW` | 6 | 15.75 | 0.046 | 2.3 | 5.0 |
| `9pt-D4-LW` | 8 | 4.95 | 0.095 | 4.1 | 4.4 |
| `9pt-D4-LW` | 10 | 2.02 | 0.154 | 6.4 | 3.7 |
| `9pt-D4-LW` | 12 | 0.96 | 0.313 | 9.1 | 4.3 |
| `9pt-D4-LW` | 16 | 0.28 | 2.509 | 16.1 | 14.7 |
| `9pt-D4-LW` | 20 | 0.12 | 8.383 | 25.1 | 25.1 |
| `9pt-D4` | 10 | 34.57 | 0.179 | 6.4 | 4.6 |
| `9pt-D4` | 20 | 8.35 | 5.640 | 25.1 | 18.2 |
| `9pt-D4` | 40 | 2.08 | 38.400 | 99.7 | 15.5 |
| `9pt-D4` | 57 | 1.03 | 214.851 | 202.3 | 29.9 |
| `5pt` | 10 | 64.21 | 0.164 | 6.4 | 3.5 |
| `5pt` | 20 | 15.51 | 4.777 | 25.1 | 12.6 |
| `5pt` | 40 | 3.80 | 54.254 | 99.7 | 17.9 |
| `5pt` | 79 | 0.92 | 63.593 | 387.6 | 2.7 |

<!-- end -->

<!-- table:freq_cost -->

| scheme | PPW | unknowns | measured worst phase (°) | factor CPU s | LU GB |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `9pt-D4-Helmholtz` | 8 | 62001 | 6.19 | 0.95 | 0.10 |
| `9pt-D4-Helmholtz` | 10 | 96721 | 2.47 | 1.80 | 0.17 |
| `9pt-D4-Helmholtz` | 13 | 164025 | 0.84 | 3.33 | 0.32 |
| `9pt-D4-Helmholtz` | 20 | 386884 | 0.15 | 11.64 | 0.79 |
| `9pt-D4-M` | 8 | 62001 | 5.85 | 1.35 | 0.10 |
| `9pt-D4-M` | 13 | 164025 | 0.82 | 3.79 | 0.32 |
| `9pt-D4` | 13 | 164025 | 71.98 | 3.95 | 0.32 |
| `5pt-tuned` | 13 | 164025 | 17.99 | 2.18 | 0.29 |
| `5pt-tuned` | 18 | 313600 | 9.32 | 5.09 | 0.56 |
| `5pt-tuned` | 26 | 654481 | 4.43 | 12.63 | 1.34 |
| `5pt` | 13 | 164025 | 72.03 | 1.53 | 0.29 |
| `5pt` | 18 | 313600 | 37.08 | 4.77 | 0.56 |
| `5pt` | 26 | 654481 | 17.64 | 25.50 | 1.34 |
| `5pt` | 35 | 1183744 | 9.70 | 65.24 | 2.46 |

<!-- end -->

</details>

## Silicon photonics

The benchmark designs a 90° bend and a 1×2 splitter in a 2.45 µm square design region. The vacuum wavelength is 1.55 µm, the guides are 223 nm wide and the relative permittivities are 12.1 and 2.07. PPW counts the wavelength in silicon.

The optimiser uses a field solve and one adjoint solve to find how every design cell affects the objective. Each scheme uses the same eight starting densities and a budget of 90 evaluations at each grid size. Each of the 160 designs is then evaluated on a grid four times finer, preserving the same physical structure.

Transmission is the power in the fundamental output modes relative to a straight guide, in decibels. The tables report the main fine-grid judge. The raw data also include a second fine-grid solver for four starts per case. [Design data](results/bench2.json)

<!-- table:design -->

| device | PPW | design solver | coarse median (dB) | fine median (dB) | fine mean (dB) | fine minimum (dB) | mean coarse minus fine (dB) | binary fine median (dB) | binary mean absolute gap (dB) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bend | 10 | `5pt` | -0.009 | -0.096 | -0.180 | -0.596 | 0.170 | -0.089 | 0.113 |
| bend | 10 | `5pt-tuned` | -0.012 | -0.024 | -0.025 | -0.050 | 0.012 | -0.076 | 0.014 |
| bend | 10 | `9pt-D4` | -0.008 | -0.190 | -0.232 | -0.550 | 0.223 | -0.200 | 0.212 |
| bend | 10 | `9pt-D4-Helmholtz` | -0.010 | -0.012 | -0.016 | -0.036 | 0.004 | -0.078 | 0.016 |
| bend | 10 | `9pt-D4-M` | -0.010 | -0.017 | -0.017 | -0.034 | 0.004 | -0.087 | 0.022 |
| bend | 12 | `5pt` | -0.007 | -0.029 | -0.071 | -0.190 | 0.064 | -0.061 | 0.064 |
| bend | 12 | `5pt-tuned` | -0.011 | -0.016 | -0.017 | -0.030 | 0.005 | -0.089 | 0.014 |
| bend | 12 | `9pt-D4` | -0.008 | -0.127 | -0.126 | -0.250 | 0.118 | -0.159 | 0.136 |
| bend | 12 | `9pt-D4-Helmholtz` | -0.012 | -0.013 | -0.015 | -0.024 | 0.002 | -0.046 | 0.024 |
| bend | 12 | `9pt-D4-M` | -0.011 | -0.013 | -0.014 | -0.023 | 0.002 | -0.053 | 0.016 |
| splitter | 10 | `5pt` | -0.003 | -0.045 | -0.202 | -1.253 | 0.192 | -0.058 | 0.510 |
| splitter | 10 | `5pt-tuned` | -0.004 | -0.011 | -0.016 | -0.045 | 0.006 | -0.033 | 0.021 |
| splitter | 10 | `9pt-D4` | -0.006 | -0.076 | -0.243 | -1.356 | 0.235 | -0.127 | 0.175 |
| splitter | 10 | `9pt-D4-Helmholtz` | -0.004 | -0.005 | -0.015 | -0.054 | 0.007 | -0.060 | 0.066 |
| splitter | 10 | `9pt-D4-M` | -0.004 | -0.005 | -0.018 | -0.065 | 0.010 | -0.031 | 0.060 |
| splitter | 12 | `5pt` | -0.006 | -0.024 | -0.103 | -0.618 | 0.090 | -0.032 | 0.297 |
| splitter | 12 | `5pt-tuned` | -0.007 | -0.008 | -0.015 | -0.045 | 0.004 | -0.051 | 0.028 |
| splitter | 12 | `9pt-D4` | -0.009 | -0.064 | -0.194 | -1.087 | 0.181 | -0.090 | 0.525 |
| splitter | 12 | `9pt-D4-Helmholtz` | -0.005 | -0.006 | -0.014 | -0.045 | 0.004 | -0.093 | 0.040 |
| splitter | 12 | `9pt-D4-M` | -0.005 | -0.007 | -0.016 | -0.053 | 0.006 | -0.054 | 0.054 |

<!-- end -->

The tuned five-point control closes much of the gap with the corrected nine-point designs. The paired wins describe these devices and starts. Thresholding the densities to two materials changes the comparison.

<details>
<summary>Paired fine-grid comparisons</summary>

<!-- table:paired -->

| paired difference on the fine grid (dB) | structure | median | mean | wins |
| :--- | ---: | ---: | ---: | ---: |
| `9pt-D4-Helmholtz` - `5pt` | grey-scale | +0.019 | +0.124 | 31 / 32 |
| `9pt-D4-Helmholtz` - `5pt` | binary | +0.019 | +0.042 | 21 / 32 |
| `9pt-D4-M` - `5pt` | grey-scale | +0.019 | +0.123 | 30 / 32 |
| `9pt-D4-M` - `5pt` | binary | +0.017 | +0.085 | 21 / 32 |
| `5pt-tuned` - `5pt` | grey-scale | +0.017 | +0.121 | 32 / 32 |
| `5pt-tuned` - `5pt` | binary | +0.014 | +0.132 | 22 / 32 |
| `9pt-D4` - `5pt` | grey-scale | -0.037 | -0.060 | 5 / 32 |
| `9pt-D4` - `5pt` | binary | -0.027 | -0.073 | 10 / 32 |
| `9pt-D4-Helmholtz` - `5pt-tuned` | grey-scale | +0.004 | +0.003 | 27 / 32 |
| `9pt-D4-Helmholtz` - `5pt-tuned` | binary | -0.004 | -0.089 | 14 / 32 |
| `9pt-D4-M` - `5pt-tuned` | grey-scale | +0.002 | +0.002 | 28 / 32 |
| `9pt-D4-M` - `5pt-tuned` | binary | -0.001 | -0.047 | 16 / 32 |

<!-- end -->

</details>

The timings use one bend and record the best CPU time over five field-and-gradient evaluations on the design grid or two solves on a finer grid. They exclude the optimiser and its filter. Fine-grid rows time the field alone, so those rows measure a different workload from the timed design steps.

<!-- table:design_cost -->

| scheme | PPW | unknowns | CPU s per evaluation | LU MB |
| :--- | ---: | ---: | ---: | ---: |
| `5pt` | 12 | 15876 | 0.059 | 18 |
| `5pt-tuned` | 12 | 15876 | 0.056 | 18 |
| `9pt-D4` | 12 | 15876 | 0.068 | 21 |
| `9pt-D4-Helmholtz` | 12 | 15876 | 0.062 | 21 |
| `9pt-D4-M` | 12 | 15876 | 0.063 | 21 |
| `5pt` (field only) | 36 | 142884 | 0.764 | 242 |
| `5pt` (field only) | 48 | 254016 | 1.557 | 443 |

<!-- end -->

## Ultrasound focusing

A 64-element array fires at 1 MHz toward an axial and a roughly 25° steered target, each about 50 mm from the array centre. The simulated sound speed ranges from 1450 to 1620 m/s. Each planner first sends a pulse backwards from the target to the array. It uses the arrival phases to set when the elements should fire.

The phase comparison uses a 32 PPW reference. RMS phase error measures how much the errors differ across the array after their mean is removed. A separate 24 PPW simulation fires each plan through the same scene with smooth interfaces. The signal column measures time-integrated squared pressure at the target relative to the reference plan. [Focusing data](results/bench3.json)

At 8 PPW, the corrected nine-point plan raises the steered target signal by 4.12 dB and reduces the lateral offset magnitude from 0.901 mm to 0.042 mm compared with the plain five-point plan.

<!-- table:focusing -->

| target | delays planned with | PPW | relative target signal (dB) | peak offset (mm) | lateral (mm) | sidelobe (dB) | width (mm) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| axial | reference plan | - | 0.00 | 0.563 | -0.002 | -11.20 | 1.45 |
| axial | no correction | - | -3.34 | 1.984 | -0.627 | -7.52 | 1.45 |
| axial | `5pt` | 6 | -3.68 | 7.194 | -0.030 | -11.06 | 1.75 |
| axial | `5pt` | 8 | -1.04 | 3.377 | -0.020 | -11.28 | 1.65 |
| axial | `5pt` | 12 | -0.19 | 1.088 | -0.010 | -11.31 | 1.55 |
| axial | `9pt-D4` | 6 | -0.07 | 1.052 | +0.079 | -10.71 | 1.45 |
| axial | `9pt-D4` | 8 | -0.02 | 0.888 | +0.042 | -10.98 | 1.45 |
| axial | `9pt-D4` | 12 | -0.00 | 0.744 | +0.017 | -11.16 | 1.45 |
| axial | `9pt-D4-LW` | 6 | -0.00 | 0.363 | +0.005 | -11.23 | 1.55 |
| axial | `9pt-D4-LW` | 8 | -0.00 | 0.506 | +0.000 | -11.22 | 1.50 |
| axial | `9pt-D4-LW` | 12 | -0.00 | 0.553 | -0.002 | -11.20 | 1.45 |
| steered | reference plan | - | 0.00 | 0.892 | +0.064 | -9.93 | 1.55 |
| steered | no correction | - | -4.11 | 4.739 | +0.954 | -5.49 | 1.40 |
| steered | `5pt` | 6 | -16.66 | 2.533 | -1.871 | -8.08 | 1.70 |
| steered | `5pt` | 8 | -4.12 | 0.941 | -0.901 | -9.67 | 1.60 |
| steered | `5pt` | 12 | -0.68 | 0.469 | -0.346 | -10.54 | 1.55 |
| steered | `9pt-D4` | 6 | -0.30 | 1.630 | +0.311 | -9.32 | 1.55 |
| steered | `9pt-D4` | 8 | -0.11 | 1.252 | +0.214 | -10.11 | 1.55 |
| steered | `9pt-D4` | 12 | -0.02 | 1.062 | +0.131 | -10.24 | 1.55 |
| steered | `9pt-D4-LW` | 6 | -0.01 | 0.799 | +0.030 | -10.23 | 1.55 |
| steered | `9pt-D4-LW` | 8 | -0.00 | 0.871 | +0.042 | -10.01 | 1.55 |
| steered | `9pt-D4-LW` | 12 | -0.00 | 0.889 | +0.060 | -9.95 | 1.55 |

<!-- end -->

<!-- table:planning_cost -->

For smooth interfaces and the steered target, the corrected nine-point plan took 1.124 CPU seconds at 8 PPW with 0.704° RMS phase error. The plain five-point plan took 292.456 CPU seconds at 40 PPW with 1.990° RMS error. That is a 260.3× CPU-time ratio for these two runs at different resolutions.

<!-- end -->

<details>
<summary>Planning errors and CPU times</summary>

<!-- table:aberration -->

| scheme | PPW | axial RMS (°) | steered RMS (°) | sharp axial RMS (°) | sharp steered RMS (°) | smooth steered mean error (°) | smooth axial CPU s | smooth steered CPU s |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `5pt` | 6 | 52.10 | 101.56 | 52.13 | 101.20 | 183.0 | 0.092 | 0.117 |
| `5pt` | 8 | 28.29 | 53.44 | 28.15 | 53.25 | 96.4 | 0.210 | 0.272 |
| `5pt` | 10 | 17.81 | 33.26 | 17.74 | 33.29 | 59.9 | 0.420 | 0.846 |
| `5pt` | 12 | 12.26 | 22.77 | 12.27 | 22.76 | 41.0 | 2.189 | 4.159 |
| `5pt` | 16 | 6.84 | 12.63 | 6.84 | 12.68 | 22.7 | 11.654 | 11.819 |
| `5pt` | 20 | 4.36 | 8.03 | 4.35 | 8.03 | 14.4 | 23.693 | 24.037 |
| `5pt` | 32 | 1.70 | 3.12 | 1.69 | 3.13 | 5.6 | 181.353 | 179.151 |
| `5pt` | 40 | 1.08 | 1.99 | 1.12 | 1.99 | 3.5 | 307.055 | 292.456 |
| `9pt-D4` | 6 | 7.77 | 15.62 | 7.89 | 16.06 | -145.5 | 0.058 | 0.143 |
| `9pt-D4` | 8 | 4.50 | 9.46 | 4.49 | 9.57 | 115.6 | 0.144 | 0.557 |
| `9pt-D4` | 10 | 2.92 | 6.23 | 2.89 | 6.20 | 72.6 | 0.346 | 1.267 |
| `9pt-D4` | 12 | 2.04 | 4.39 | 2.00 | 4.41 | 49.9 | 1.848 | 1.869 |
| `9pt-D4` | 16 | 1.16 | 2.50 | 1.17 | 2.58 | 27.8 | 13.335 | 13.686 |
| `9pt-D4` | 20 | 0.74 | 1.61 | 0.78 | 1.66 | 17.7 | 24.840 | 28.265 |
| `9pt-D4` | 32 | 0.29 | 0.63 | 0.29 | 0.64 | 6.9 | 147.101 | 143.819 |
| `9pt-D4-LW` | 6 | 1.70 | 2.46 | 1.99 | 2.76 | 24.8 | 0.170 | 0.233 |
| `9pt-D4-LW` | 8 | 0.50 | 0.70 | 0.75 | 1.08 | 7.9 | 0.885 | 1.124 |
| `9pt-D4-LW` | 10 | 0.20 | 0.27 | 0.46 | 0.72 | 3.2 | 9.021 | 4.064 |
| `9pt-D4-LW` | 12 | 0.09 | 0.13 | 0.47 | 0.54 | 1.5 | 15.487 | 6.003 |
| `9pt-D4-LW` | 16 | 0.03 | 0.04 | 0.23 | 0.26 | 0.5 | 35.779 | 24.665 |
| `9pt-D4-LW` | 20 | 0.01 | 0.01 | 0.23 | 0.24 | 0.2 | 61.740 | 67.393 |

<!-- end -->

</details>

The envelope experiment removes the fast carrier oscillation from the propagated field. The implicit steps compare with the fixed point of the same discrete equation. Rows marked “vs exact” compare with the analytic point-source field. Removing the first time derivative from the envelope equation is a negative control. [Envelope data](results/bench3_envelope.json)

<details>
<summary>Envelope measurements</summary>

<!-- table:envelope -->

| method | step (periods) | CPU s | relative difference |
| :--- | ---: | ---: | ---: |
| direct frequency-domain solve | 0.000 | 0.60 | 0 |
| implicit envelope | 0.250 | 1.22 | 3.5e-03 |
| implicit envelope | 0.500 | 0.66 | 5.0e-03 |
| implicit envelope | 1.000 | 0.41 | 1.4e-02 |
| implicit envelope | 2.000 | 0.25 | 1.8e-01 |
| implicit envelope, drift deleted | 0.500 | - | 1.0e+62 |
| explicit carrier 9pt-D4 (vs exact) | 0.067 | 0.03 | 9.1e-02 |
| explicit carrier 9pt-D4-LW (vs exact) | 0.062 | 0.03 | 2.7e-02 |
| envelope fixed point (vs exact) | 0.000 | - | 2.2e-01 |

<!-- end -->

</details>

## Scope and limits

- The optical solve uses 2D scalar Helmholtz physics for the electric field perpendicular to the plane. A full 3D silicon device can have vector, vertical confinement and radiation effects absent from this model. The fine simulations estimate transmission for the two tested geometries.

- The dispersion cancellation is a uniform-medium result. Sharp interfaces, short wavelengths on the grid and sources can change the observed accuracy. The local frequency correction improves phase while retaining a point-source amplitude error. The larger direct solves also need substantial memory.

- A perfectly matched layer, or PML, absorbs outgoing waves at the grid edge. The pulse test measures a reflected-field difference below 0.001 relative to the peak reference field in its uniform test box. Layer thickness, grazing angles and material changes affect reflection. Use time steps below the tested uniform-medium stability limits.

- The acoustic study uses a scalar pressure wave and a prescribed sound-speed map. The signal and focus metrics are for a simulation with no clinical validation. Tissue attenuation, variable density, heating and nonlinear effects are outside its scope. The results do not establish exposure, treatment settings or safety.

## Build and verify

Use a Python 3.10 or newer environment outside this folder. The time solver builds the included C99 source at first use. A C compiler available as `cc` or a compatible compiler is required for time stepping. The build uses a temporary directory.

```sh
python3 -m pip install 'numpy>=1.26' 'scipy>=1.11'
export CUDA_VISIBLE_DEVICES=""
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
sha256sum -c --strict SHA256SUMS
python3 -I -B tests/verify_all.py
python3 -I -O -B tests/verify_all.py
python3 -I -B -W error tests/verify_all.py
python3 -I -B benchmarks/make_tables.py --check
```

Run `sh run_all.sh` from this folder to regenerate the benchmark data and tables. `JOBS` controls parallel workers and defaults to two. The largest sparse solves need several gigabytes per worker. Regeneration changes the recorded timing files and their digests. Use `python3 -I -B benchmarks/make_tables.py --print` for more tables, including the photonic grid and wavelength studies.

Install the importable package with `python3 -m pip install .`. Use `HelmholtzSolver` for single-frequency fields and material gradients, `WaveSolver` for time stepping, `photonics.design` for inverse design and `ultrasound.Scene` for the focusing study.

For example, this solves for the field from a point source in a uniform medium and differentiates the power at one observation point with respect to every cell's relative permittivity.

```python
import numpy as np
from optifab_d4_wave.helmholtz import HelmholtzSolver

n, h, k0 = 100, 0.04, 2 * np.pi / 1.55
solver = HelmholtzSolver((n, n), h, k0, npml=12, scheme="9pt-D4-M")
eps = np.full((n, n), 2.07)
current = np.zeros((n, n))
current[50, 30] = 1 / h**2
field = solver.field(eps, current)
port = np.zeros_like(current)
port[50, 70] = 1
amplitude = (port * field).sum()
gradient = solver.permittivity_gradient(eps, field, np.conj(amplitude) * port)
```

[PolyForm Noncommercial License 1.0.0](LICENSE)
