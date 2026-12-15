# Apparent wind, hydrofoil drag and staged compression

For positive drag ratios `d₁` and `d₂`, the apparent-wind model gives an
optimal squared speed ratio of
`(1 + d₁²)(1 + d₂²) / (d₁ + d₂)²` when `d₁ d₂ < 1`.
At `d₁ = d₂ = 3/5` this is `289/225`, even though the beam-reach
speed ratio is only `8/15`. The hydrofoil example also changes regime.
At speed 1 the foil incurs more drag than the hull. At speed 10 the
hull-to-foil drag ratio is `102000/809`.

Splitting a fixed compression equally over `N` stages scales the cubic
loss by `1/N²`. Fixed overhead can reverse the advantage of more stages.
For the seven-station area profile, subtracting the wing contribution
from the fuselage before adding the wing reduces the sum of squared
second differences from 46 to 0.

The remaining proofs cover rotor and stator periodicity, vibration
isolation, impedance and wave cancellation, trim drag and feedback
stability, grain-boundary yield, and coherent sums and aliasing in arrays.

## Scope

[Lean](lean/AeroMaritimeOperators.lean) proves integer identities and
inequalities, with denominators cleared where needed. Of 265 theorems,
153 concern the operators and 112 support the arithmetic. The library
uses only Init. Every theorem has an empty axiom set.

The [oracle](aero_maritime_oracle.py) evaluates instances with integers
and rational numbers. The [benchmarks](aero_maritime_benchmarks.py)
use floating-point sweeps and seeded trials. These numerical comparisons
are separate from the proofs. All results concern the stated models.
They do not establish measured vehicle performance.

## Reproduce

From the repository root, use Python 3 with the standard library, Lean
4.36.0 and a matching `leanchecker` on PATH. Set `LEAN_LOCK` to the
shared build lock file. The direct build runs in a temporary copy because
the verifier rejects build caches in the study directory.

```bash
set -e
cd studies/aero-maritime-operators
sha256sum -c SHA256SUMS
work=$(mktemp -d)
cp -R lean "$work/"
(
  cd "$work/lean"
  flock "${LEAN_LOCK:?}" bash -ec 'lake build && lake env leanchecker --fresh AeroMaritimeOperators && lake env lean VerifyAxioms.lean'
)
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
  flock "$LEAN_LOCK" python3 $flags verify_aero_maritime_operators.py
  python3 $flags test_aero_maritime_operators.py
done
```

Each live run checks six groups and runs 16 control tests. Compare
`CERT_SHA256` across modes on the same platform. The digest covers the
canonical JSON payload, including floating-point results. Use `--json`
on the verifier to inspect the payload and its digest. A static-only
run skips live checks and exits with status 1.
