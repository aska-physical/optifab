# Which mirror pose and which reflected ray?

**MODEL / CHECKER** · Six exact strut lengths admit **40 distinct poses** on
Dietmaier's platform. With the specific actuator perturbation below, the count
stays at 40 while the number of mirror normals pointing against the selected
one changes from 18 to 19.

The same ambiguity occurs in the inverse optical problem. For each of 1,040
targets near a caustic, **three rays** reach the target after reflecting off
a paraboloid and a spherical cap. Damped Newton missed every certified ray
on 149 trials even though its largest equation residual on *any* trial was
below $10^{-13}$. The remaining question for a converged solve is which of the
three rays it found.

These are idealised fixtures. No telescope, actuator or optical bench was
measured. The study runs independently of the campus model.

## Reproduce

From this directory, with Python 3.10+ and a C11 compiler, run

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B study.py
python3 -I -B study.py --boxes > boxes.json
ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 \
  python3 -I -B study.py --sanitize
python3 -I -B -m unittest discover
python3 -I -O -B -m unittest discover
python3 -I -B -W error -m unittest discover
```

[study.py](study.py) compiles into a temporary directory, using `CC` or `cc`.
The release build uses `-O3 -std=c11 -Wall -Wextra -Werror -pedantic`. The
sanitised build substitutes `-O1 -g -fsanitize=address,undefined`, retains
frame pointers and stops on the first error. JSON goes to stdout, subprocess
timings to stderr. With `--boxes` each centre and the common coordinate radius
are rational strings. Pose coordinates are $(u_1,u_2,u_3,p_1,p_2,p_3)$ with
a chart tag and a zero-based nominal index. Ray coordinates are $(x,y,u,v)$.

## What makes the count exact

The C programs supply decimal candidates. The independent Python equations
use `fractions.Fraction` throughout. [exact.py](exact.py) builds the closed box
$X=c+[-r,r]^n$, inverts the midpoint Jacobian over the rationals and checks
every row of the Krawczyk inclusion using interval derivatives.

```math
C=DF(c)^{-1},\qquad
|(CF(c))_i|+r\sum_j\sup |(I-C\,DF(X))_{ij}| < r .
```

The map $x\mapsto x-CF(x)$ takes the box strictly into itself and contracts
in the maximum norm. This proves one simple root there. A failed test leaves
the box undecided. The separate upper bounds below are what let us conclude
that the lists are complete for these inputs.

## Gough–Stewart forward kinematics

[poses.c](poses.c) starts 16,384 times per mount. It draws a quaternion and
a direction for the first strut, then solves the six length equations by
spatial twist Newton. Every fourth start tracks eight steps of a straight
homotopy from its own squared lengths to the requested ones. Tracking can
lose branches. Every surviving distinct proposal goes through [poses.py](poses.py),
which takes one rational Newton correction, rounds the centre to a grid of
$10^{-18}$ and tests a box of radius $10^{-13}$.

The two stereographic charts live on the unit quaternion **double cover**.
With $d=1+u^\top u$, their common formula is

```math
q_\pm(u)=(\pm(2-d)/d,\ 2u/d),\qquad
F_i=\|R(q)b_i+p-a_i\|^2-\ell_i^2.
```

For the same lift the transition is $u\mapsto u/(u^\top u)$. At half turns
$u^\top u=1$ and both charts are regular. The solver updates the lift by
left multiplication with $q_+(\omega/4)$ and selects the bounded chart only
for output. Differentiation never crosses a chart-selection rule. Chart 0
uses the plus sign and chart 1 the minus sign. Antipodal lifts represent
the same rotation, so the disjointness test encloses all 12 entries of
$(R,p)$ and finds a strictly separated entry for every pair. This also catches duplicates across charts.

### Fixtures and margins

The [Dietmaier data](dietmaier.txt) are the six base and platform triples
and squared lengths from the [PHCpack example](https://homepages.math.uic.edu/~jan/Demo/stewgou40.html),
squaring the given decimals exactly. [Hauenstein and Sottile](https://franksottile.github.io/research/stories/alphaCertified/Stewart/index.html)
previously certified the 40 positions. No solution list seeds the search here.
We attach a model mirror with local normal $e_3$ and select the unique pose
with $p_z>1/2$.

For the three paired-joint mounts let $A_i=3e_i-\mathbf{1}$ and $B_j=\beta_j A_j$.
Join each $B_j$ to both $A_i$ with $i\ne j$. The design lengths come from
$R=I$, $p=h\mathbf{1}$. The balanced mount uses $\beta_j=-7/10$ and $h=9/5$.
The near-singular one uses $\beta=(799/1000,-2/5,-2/5)$ and $h=3$.
Select the pose within $10^{-4}$ of the design in every entry of $(R,p)$.
The platform normal is along $\mathbf{1}$. Both noisy fixtures add
$10^{-6}(1,-2,3,-4,5,-6)$ to the squared lengths in file order or increasing
$(j,i)$ order. Flipped means a negative dot product with the selected normal.
Every nonselected assembly counts as a ghost. Joint travel, strut collisions
and the mechanical feasibility of changing assembly are outside the model.

All bounds in the table are rounded down. Gap is the minimum pairwise
maximum-entry separation. The determinant and minimum eigenvalue columns take
the worst case across **all** assemblies.

| Mount | Poses | Flipped | Gap | det K | min eigenvalue | Nominal min eigenvalue |
|---|---:|---:|---:|---:|---:|---:|
| Dietmaier | 40 | 18 | 1/8 | $2^{-33}$ | $2^{-31}$ | 1/256 |
| Dietmaier with noise | 40 | 19 | 1/8 | $2^{-33}$ | $2^{-31}$ | 1/256 |
| Balanced | 16 | 12 | 1 | 1 | 1/32 | 1/4 |
| Balanced with noise | 16 | 12 | 1 | 1 | 1/32 | 1/4 |
| Near singular | 16 | 4 | 1/8 | $2^{-20}$ | $2^{-24}$ | $2^{-24}$ |

Use unit axial springs without preload and a twist $(\omega,v)$ about the
platform origin, in radians and model length units. The scale matters when
comparing rotation and translation. With $r_i=Rb_i$, $d_i=r_i+p-a_i$ and
$W_i=(r_i\times d_i,d_i)$, the length Jacobian is
$J=\mathrm{diag}(1/\ell_i)W$ and $K=J^\top J$.

At each root take $C=W(c)^{-1}$. The checker bounds $\|I-CW\|_2$ by
$\rho=3\sup\|I-CW(X)\|_\infty<1$ using interval row sums and $\sqrt{6}<3$.
Each singular value of $CW$ is at least $1-\rho$. Factoring $J^{-1}$ and
bounding $\|C\,\mathrm{diag}(\ell)\|_2$ by its Frobenius norm gives

```math
\det K\ \ge\ \frac{\det W(c)^2(1-\rho)^{12}}{\prod_j\ell_j^2},
\qquad
\lambda_{\min}(K)\ \ge\ \frac{(1-\rho)^2}{\sum_{ij}C_{ij}^2\ell_j^2}.
```

Change just $\beta_1$ from $799/1000$ to $4/5$ and recompute the design
lengths. At the planted pose a nonzero five-row minor and the null twist
$(-13,-16,-16,0,36,-36)$ give rank five. In the nearby design the Rayleigh
quotient along that same twist bounds the nominal minimum eigenvalue
**above** by $675/2522901497$. This separates the weak pose from the
well-conditioned one even allowing for the conservatism of the lower bounds.

### Why another assembly cannot be hiding

* A general six-leg platform has [complex degree 40](https://franksottile.github.io/research/pages/ERAG/S3/3.html).
  Suppose an extra pose existed, even on a singular component. Vary the
  anchors slightly and set the lengths from that pose. It can be made
  regular since its twist determinant is a nonzero polynomial in the anchors.
  For example choose three rows with $r=0,d=e_i$ and three with
  $r=e_i,d=e_{i+1}$ cyclically. The other 40 regular poses persist. Now
  perturb all inputs generically. All 41 would persist, contradicting the degree.
* In a paired mount each moving joint lies on a circle, the transverse
  intersection of two spheres. The checker verifies this and noncollinearity
  of the platform triangle. Parametrise each conic by a projective line.
  On a sphere the squared position norm is affine in the position, so the
  three edge constraints have multidegrees $(2,2,0),(0,2,2),(2,0,2)$.
  The [multihomogeneous Bézout bound](https://homepages.math.uic.edu/~jan/mcs563s14/lec07.pdf)
  is the coefficient of $abc$ in $8(a+b)(b+c)(c+a)$, namely **16**.
  A labelled triangle fixes one proper rigid pose. Its three independent
  edge differentials leave exactly the six infinitesimal rigid motions.
  A nonzero tangent solution on the circles would therefore contradict
  invertibility of $W$. All 16 roots are simple. An extra triple could be
  made simple while fixing it by perturbing the three edge polynomials
  within their multidegrees, assigning independent first derivatives in
  cyclic order. Again the known roots persist, exceeding the bound.

## Two curved mirrors

Take $S=(0,0,s)$, $T=(t,0,3+h)$ and let the two reflection points be

```math
P=(x,y,w),\quad w=(x^2+y^2)/4,\quad
Q=(0,0,3)+N,\quad N=(2u,2v,1-r)/D,\quad r=u^2+v^2,\quad D=1+r.
```

The apertures are $x^2+y^2\le1$ and $r\le4/25$. The reflective sides face
along $(-x/2,-y/2,1)$ and $-N$ respectively. At **both** points the dot
products of that normal with the vectors to the preceding and following
points must be strictly positive throughout the box. This fixes the direction
lost in the polynomial collinearity tests. Validity here assumes ideal
specular surfaces, point endpoints and no additional stops or supports.

Write $a=Q-P$ and $b=a-2(a\cdot N)N$. The first reflected direction, up
to a positive scale, is $c=((1-s)x,(1-s)y,w^2+(3-s)w+s)$. Equate the two
transverse components of $a c_z-c a_z$ and $(T-Q)b_z-b(T-Q)_z$ to zero.
The factors $c_z>0$ and $h-N_z<0$ in our apertures make these projections
sufficient. The first reflected ray lies in the meridional plane through the
axis and $P$. This plane therefore contains $Q$, its radial normal, the
second reflected ray and the off-axis target. An axial first hit cannot
reach it. Thus every physical path has $y=v=0$.

### At focus and at the fold

For $s=1$ the first bounce is vertical. [optics.py](optics.py) checks the
four polynomials $Dx-2u$, $Dy-2v$, $t(-1+6r-r^2)+uA$, $vA$, with
$A=4h-2-(4h+2)r$. The meridional quartic in $u$ has one isolated root in
each of $(-100,-1),(-2/5,0),(0,1/5),(1/5,2/5)$ on every benchmark case.
The boxes have radius $10^{-10}$. The first interval gives a negative
incidence sign at the sphere, outside the cap. The other three give the
opposite-side ghost, the selected chief ray and its neighbouring branch,
called the twin. **All three** satisfy the reflection law.

At $h=1314/2197$, $t_0=125/2197$ the quartic becomes

```math
f(u,t_0)=-(5u-1)^2(5u^2+388u+125)/2197.
```

At $u=1/5$ the derivatives $f_{uu}=-60/13$ and $f_t=-476/625$ give a
quadratic fold. The two local solutions coalesce and disappear as $t$
increases through $t_0$. [fold.py](fold.py) also differentiates the sum of
the **three segment lengths** at that path. It checks the rational lengths
by squaring, a zero gradient, a nonsingular three-row principal minor and
the Hessian null vector $(300/169,0,1,0)$. The Krawczyk midpoint inverse
fails exactly there. This is a physical loss of rank in the model.

### Moving the source off focus

For $s=999/1000$ and $t=t_0-10^{-4}$ the two bounces are fully coupled.
[rays.c](rays.c) solves the vector equations by four-variable Newton with
central differences. [defocus.py](defocus.py) clears $D$ and $D^2$ and
differentiates the resulting polynomials independently with dual numbers.
Three front-facing solutions pass the four-dimensional inclusion.

At $y=v=0$ the two remaining equations have bidegrees $(5,2)$ and $(2,4)$
in $(x,u)$. Their $7\times7$ Sylvester determinant in $x$ has degree at
most 24 in $u$. On each of the three cap intervals $(l,b)$, interpolate
$(1+z)^{24}\,\mathrm{Res}((l+bz)/(1+z))$ at the integers 0 through 24.
The checker excludes endpoint roots and obtains one sign variation each.
Descartes' rule allows at most one root per interval counting multiplicity.
Two different common $x$ at one $u$ would give independent kernel vectors
$(1,x,\ldots,x^6)$, forcing every cofactor to vanish and the determinant
to have a multiple root. This proves completeness inside the apertures.

## How often does a single start reach the chief ray?

The 1,040 distinct focused targets have $t=t_0-(104+9k)/(104\cdot10^d)$,
with $d=5,\ldots,14$ and $k=103,\ldots,0$. Both double precision baselines
cycle through the same eight $(u,v)$ starts in [rays.c](rays.c), including
off-axis starts and one on the ghost side, with $x=2u/D,y=2v/D$. Newton
halves a step until the squared residual falls. Levenberg–Marquardt starts
at damping $10^{-3}$, divides it by three after improvement and multiplies
it by ten on rejection. They stop at a residual two-norm of at most
$10^{-13}$, on solver failure or after 80 iterations.

The checker ignores reported residuals. A hit requires an exact maximum
absolute polynomial residual at most $10^{-12}$ and a maximum coordinate
error at most $10^{-8}$ relative to a certified root. An ambiguous interval
comparison stops the run. The smallest certified chief to twin separation
in $u$ was at least $1.14695\times10^{-7}$.

| Single start | Chief | Twin | Ghost | Miss | Miss with residual ≤ $10^{-12}$ |
|---|---:|---:|---:|---:|---:|
| Damped Newton | 317 | 314 | 260 | 149 | 149 |
| Levenberg–Marquardt | 200 | 436 | 130 | 274 | 207 |
| Newton, nearest 208 targets | 17 | 11 | 52 | 128 | 128 |
| LM, nearest 208 targets | 5 | 9 | 26 | 168 | 168 |

The wrong-branch rates (twin plus ghost) were **574/1,040** and **566/1,040**.
The ghost rates alone were 25% and 12.5%. Counting *all* physical roots,
single starts missed 2,229 and 2,354 of 3,120 respectively. By construction
one start can return at most one path. Four meridional starts at
$u=0.15,0.25,-0.30,-80$ with long-double quartic polishing produced all
3,120 physical roots and 1,040 rejected backside roots. The maxima of the
recomputed residuals were bounded by $10^{-19}$ on these physical proposals,
$8.993\times10^{-14}$ for Newton and $1.619\times10^{-7}$ for LM.
The rates reflect these starts, stopping rules and unequal search budgets.
They cannot be extrapolated to general optical systems.

### A branch jump with the same start

A separate grid search over starting coordinates in steps of 0.01 located
three useful counterexamples. Hold each start fixed and change only
$t_0-t$ from $1031/10400000$ to $10^{-9}$. Both endpoints occur in the
benchmark, so the same rational root boxes decide the branch at each end.

| Start $(u,v)$ | Newton | LM |
|---|---|---|
| $(-0.14,0.02)$ | Chief → twin | Chief → chief |
| $(0.13,0.13)$ | Chief → chief | Chief → twin |
| $(0.07,0.16)$ | Twin → ghost | Twin → twin |

These deliberately selected trials are excluded from the rate estimates.
They demonstrate sensitivity of the solver's basin of attraction to target
position while the three physical solutions still exist.

### Cost

One CPU run with GCC 16.2 and Python 3.12 took 359 ms for 81,920 pose
starts and 16.9 ms for 1,040 focused cases including both baselines, about
228,000 starts/s and 61,700 cases/s respectively. These are C subprocess
wall times including I/O. The full release run with compilation and all
rational checks took 12 s. Floating results and timings can vary by build.
