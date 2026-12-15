For the four-wheel Mecanum drive, the forward map $J$ sends wheel rates to the normalized body twist $v=(v_x,v_y,\omega)$. The Moore–Penrose pseudoinverse $J^+$ and passive null direction $n$ satisfy

$$
4J=\begin{pmatrix}
1&1&1&1\\
-1&1&-1&1\\
-1&-1&1&1
\end{pmatrix},\qquad
J^+=4J^\top,\qquad n=(1,-1,-1,1)^\top.
$$

The rows of $J$ are orthogonal with equal norm, so $JJ^\top=I_3/4$ and $JJ^+=I_3$. Since $Jn=0$, all commands for the same twist have the form $J^+v+\alpha n$. Their squared norm is $4\|v\|^2+4\alpha^2$. With $u_r=n/2$, the zero-scrubbing projection $P_\perp=I_4-u_ru_r^\top=J^+J$ removes exactly the null component. A preload can move wheels out of a dead zone while preserving the twist, at a cost of $4\alpha^2$ in squared effort.

For a conventional wheel with unit heading $(c,s)$, the no-slip constraint is $-s v_x+c v_y=0$. The study compares this restriction with three-omni and four-Mecanum motion. It also gives examples where wheel alignment reduces rank, friction limits rule out every preload, or overlapping payloads demand incompatible contact velocities.

Lean proves integer identities with denominators cleared, using only Init. The three-omni energy specialization in Lean assumes $s^2=3$ over integers, which has no integer solution. The Python oracle checks that geometry on exact examples using rational pairs $a+b\sqrt{3}$. The seeded trajectory and backlash simulations use floating point. Zero scrub here means zero kinematic residual under the stated constraints. It does not guarantee traction on hardware.

## Reproduce

Run from this directory with Python 3.10 or later, Lean 4.36.0, Lake, leanchecker and flock on PATH. Start with a clean checkout. The verifier rejects build caches and runs Lean in a temporary copy.

~~~bash
set -e
sha256sum -c SHA256SUMS
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
  flock /tmp/lean_build.lock python3 $flags verify_omni_roller_operators.py
  python3 $flags test_omni_roller_operators.py
done
~~~

Each run evaluates 71 checks and runs 16 tests. The verifier hashes the canonical JSON payload, including numerical results that can vary across platforms. Add `--json` to inspect it.

To replay the 282 theorem audits separately without leaving a build cache in the study, run the following in the same directory.

~~~bash
(
  set -e
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  cp -R lean "$work/"
  cd "$work/lean"
  flock /tmp/lean_build.lock bash -ec '
    lake build
    lake env leanchecker --fresh OmniRollerOperators
    lake env lean VerifyAxioms.lean
  '
)
~~~
