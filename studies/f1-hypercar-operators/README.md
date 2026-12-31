# Jet ignition, valve lift, hybrid allocation and chassis control

On a 96-step grid, eight evenly spaced ignition sites reduce the maximum distance
to a site from 48 to 6 steps. Clustering all eight at one end leaves a distance
of 88, beyond the 12-step knock threshold.

| Operator | Result in the stated model |
| --- | --- |
| Camless valve lift | The rectangular lift integral is twice the triangular integral. A finite slew limit costs area. |
| Hybrid energy allocation | A common marginal price certifies optimal allocation under segment caps. At 4/5 efficiency the deployment value must exceed 5/4 of the harvest value for a profit. |
| Two-terminal inerter | Equal acceleration shifts cancel in the relative force. A grounded mass breaks this invariance. |
| Friction-circle torque vectoring | Independent wheel limits give a 5/2 gain in the asymmetric example and no gain under symmetric loading. |
| Venturi floor control | The discrete map alternates between 20 and 5. A floor at 12 gives a fixed point. |
| Helmholtz phase and axial flux | Coherent energy scales as the square of the source count. Alternating pairs cancel. The axial-to-radial torque ratio is radius divided by length for positive dimensions and stress. |

Lean 4.36.0 uses only Init. The 146 domain theorems and 97 arithmetic lemmas
all have empty axiom dependencies. The Python oracle uses integers and exact
fractions. The runner also uses floating point for numerical comparisons,
including frequency response and time integration. These simulations are
separate from the proofs. The examples make no measured vehicle performance claims.

## Reproduce

From the repository root, use Python 3.11+ with its standard library, the pinned
Lean toolchain and leanchecker on PATH. The verifier repeats the live Lean
checks in a temporary directory. Each run checks six gates and 16 negative
controls and compares the regenerated certificate byte for byte.

```sh
cd studies/f1-hypercar-operators
sha256sum -c SHA256SUMS
flock /tmp/lean_build.lock bash -c 'cd lean && lake build && lake env leanchecker --fresh F1HypercarOperators && lake env lean VerifyAxioms.lean'
flock /tmp/lean_build.lock python3 -I -B f1_hypercar_verify.py --check
flock /tmp/lean_build.lock python3 -I -O -B f1_hypercar_verify.py --check
flock /tmp/lean_build.lock python3 -I -B -W error f1_hypercar_verify.py --check
```

To regenerate `certificate.json`, run `python3 -I -B f1_hypercar_runner.py`.
The certificate includes numerical results, so different maths libraries can
affect its last digits. The recorded run used Python 3.14.8 on Linux.
