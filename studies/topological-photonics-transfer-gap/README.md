# Transfer gaps and SSH edge modes

Ahraz Arifuddin

Swap the SSH hoppings from $(1,2)$ to $(2,1)$. The bulk gap stays at 2. The left-edge ratio changes from $-1/2$ to $-2$. Both solve the zero-energy recursion. Only the first gives a normalizable left-edge state.

| $(t_1,t_2)$ | $2\lvert t_2-t_1\rvert$ | $\rho$ | Squared norm through $N$ cells |
| --- | ---: | ---: | --- |
| $(1,2)$ | 2 | $-1/2$ | $4(1-4^{-N})/3 < 4/3$ |
| $(1,1)$ | 0 | $-1$ | $N$ |
| $(2,1)$ | 2 | $-2$ | $(4^N-1)/3$ |

The state lives on the half-line with $\psi_{A,0}=1$ and $\psi_B=0$. Truncate it to four open cells at $(1,2)$ and the squared norm is $85/64$. The first seven entries of $H\psi$ vanish. The last is $-1/8$. The verifier checks that residual explicitly.

## Transfer cell

The two shear layers give

$$
M=\begin{pmatrix}1&0\\y&1\end{pmatrix}
  \begin{pmatrix}1&x\\0&1\end{pmatrix},
\qquad \det M=1,\qquad \tau=2+xy.
$$

The characteristic polynomial is $\lambda^2-\tau\lambda+1$. For $|\tau|=n/d$ with $d>0$, compare $n^2$ and $(2d)^2$. Their difference is $d^2\Delta$.

| $x$ | $y$ | $\tau$ | $\Delta$ | Regime |
| ---: | ---: | ---: | ---: | --- |
| 1 | 1 | 3 | 5 | Hyperbolic gap |
| 1 | 0 | 2 | 0 | Band edge |
| 1 | $-1/2$ | $3/2$ | $-7/4$ | Elliptic passband |

Cayley–Hamilton gives $M^2=\tau M-I$. The traces $T_n=\operatorname{tr}(M^n)$ obey $T_{n+2}=\tau T_{n+1}-T_n$. The full-trace Fricke polynomial
$F(x,y,z)=x^2+y^2+z^2-xyz-4$
is constant on $(\tau,T_n,T_{n+1})$ and invariant under $(x,y,z)\mapsto(y,z,yz-x)$. This normalization is four times the half-trace KKT invariant. The verifier also checks mixed cells where the invariant can be nonzero.

## What Lean proves

The standalone package uses Lean 4.36.0 and imports only Init and local modules. A pair $(p,m)$ represents the integer $p-m$. The relation `≃` compares values by cross addition. Rational identities clear positive denominators.

- [Arithmetic](lean/Photonics/Arithmetic.lean) proves determinant multiplicativity, product closure, the characteristic polynomial and Cayley–Hamilton. [Bands](lean/Photonics/Bands.lean) proves all three discriminant equivalences. [Trace](lean/Photonics/Trace.lean) proves the recurrence for actual matrix powers.
- [SSH](lean/Photonics/SSH.lean) defines the missing left neighbor as zero. The sign flip on B squares to identity and anticommutes with the Hamiltonian. The B equation gives $t_2^n\psi_{A,n}=(-t_1)^n\psi_{A,0}$.
- [Norm](lean/Photonics/Norm.lean) sets $A=|t_1|^2$, $B=|t_2|^2>0$ after common scaling. The partial squared norm is $S_N/B^N$. The proof gives $(B-A)S_N=B(B^N-A^N)$. Uniform boundedness over every cutoff is equivalent to $|t_1|<|t_2|$. Otherwise the partial norm is at least $N$. At ratio $-2$ the amplitude magnitude is $2^n\ge n+1$.
- [Bulk](lean/Photonics/Bulk.lean) uses $X=Dt_1$, $Y=Dt_2$, $u=Y(1+\cos k)$ and $v=Y|\sin k|$. The circle equation becomes $u^2+v^2=2Yu$. With $d_x=t_1+t_2\cos k$ and $d_y=t_2\sin k$, the proof gives
  $D^2(d_x^2+d_y^2)=(X-Y)^2+2Xu$.
  For positive hoppings this vanishes exactly at $t_1=t_2$ and $\cos k=-1$.
- [Photonics](lean/Photonics.lean) connects the scaled formulas and proves the Fibonacci trace map invariant. The shear cell and the SSH chain are separate models. Their boundary examples use separate parameters.

## Replay

Run from this directory. The standard-library verifier regenerates the certificate. The checksums pin both the script and the output.

```sh
set -e
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
  python3 $flags verify_topological_photonics_transfer_gap.py
  sha256sum -c SHA256SUMS
done
cd lean
lake build
lake env leanchecker --fresh Photonics
```

Each of the 66 theorems has a corresponding `#print axioms` command. All dependency lists are empty. The Python run checks 729 exact identities and inequalities, including a mass perturbation that breaks chiral symmetry and a hopping perturbation that preserves it.
