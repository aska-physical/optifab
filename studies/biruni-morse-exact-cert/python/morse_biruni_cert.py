"""Exact-Q Sylvester congruence Morse-index and al-Biruni stereographic certifier.

Integrates two exact rational methods for optifab hexapod mounts and catoptric mirrors:
1. Exact rational Lagrange congruent diagonalization, Bareiss determinant, and
   interval-box Sylvester-Gershgorin certification for 6-DOF hexapod stiffness matrices
   (material stiffness K = W^T diag(1/l_i^2) W and prestressed tangent stiffness
   H(tau) = K + sum tau_i G_i), with empirical comparison against IEEE-754 float64
   Jacobi eigenvalues and a matched random symmetric-matrix congruence null.
2. Exact rational al-Biruni two-shadow involution (s * s' = h^2 from Ifrad al-Maqal
   fi Amr al-Zilal) and its exact isomorphism with 2D stereographic hemisphere flip
   (n_z(1/r) = -n_z(r)) and 3D SO(3) quaternion chart transition on optifab's atlas.

Pure Python standard library only; zero floating-point arithmetic in exact checks;
zero bare assert statements (all validation raises explicit ValueError/TypeError).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
import math
import time
from typing import Any


BASIS: tuple[tuple[int, int, int], ...] = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
FLEX: tuple[int, ...] = (-13, -16, -16, 0, 36, -36)

# Exact rational Dietmaier 40-pose hexapod fixture (base a, platform b, squared length l^2).
DIETMAIER_RAW: tuple[tuple[str, ...], ...] = (
    ("0", "0", "0", "0", "0", "0", "1"),
    ("1.107915", "0", "0", "0.542805", "0", "0", "0.416379825625"),
    ("0.549094", "0.756063", "0", "0.956919", "-0.528915", "0", "1.180012928656"),
    ("0.735077", "-0.223935", "0.525991", "0.665885", "-0.353482", "1.402538", "2.260328826721"),
    ("0.514188", "-0.526063", "-0.368418", "0.478359", "1.158742", "0.107672", "1.643352216489"),
    ("0.590473", "0.094733", "-0.205018", "-0.137087", "-0.235121", "0.353913", "0.594550487041"),
)


def to_q(x: Any) -> Q:
    """Convert int or Fraction to Fraction; strictly reject floats and bools."""
    if type(x) is int:
        return Q(x, 1)
    if type(x) is Q:
        return x
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def q_to_pair(x: Q) -> list[str]:
    """Serialize Fraction as exact base-10 string pair [num, den] for lossless JSON."""
    x = to_q(x)
    return [str(x.numerator), str(x.denominator)]


def pair_to_q(pair: Any) -> Q:
    """Deserialize exact [num, den] integer-string pair into Fraction."""
    if not isinstance(pair, (list, tuple)) or len(pair) != 2:
        raise ValueError("rational pair must have length 2")
    num_s, den_s = pair
    if isinstance(num_s, bool) or isinstance(den_s, bool):
        raise ValueError("boolean not allowed in rational pair")
    if isinstance(num_s, int) and isinstance(den_s, int):
        num, den = num_s, den_s
    elif isinstance(num_s, str) and isinstance(den_s, str):
        num, den = int(num_s, 10), int(den_s, 10)
    else:
        raise ValueError("rational pair entries must be ints or decimal strings")
    if den <= 0:
        raise ValueError("rational denominator must be strictly positive")
    return Q(num, den)


@dataclass(frozen=True, slots=True)
class Interval:
    """Closed exact rational interval [lo, hi]."""

    lo: Q
    hi: Q

    def __post_init__(self) -> None:
        lo_q = to_q(self.lo)
        hi_q = to_q(self.hi)
        if lo_q > hi_q:
            raise ValueError("reversed interval: lo > hi")
        object.__setattr__(self, "lo", lo_q)
        object.__setattr__(self, "hi", hi_q)

    def mag(self) -> Q:
        return self.hi if self.hi >= -self.lo else -self.lo

    def add(self, other: Interval) -> Interval:
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def scale(self, c: Q) -> Interval:
        c_q = to_q(c)
        if c_q >= 0:
            return Interval(self.lo * c_q, self.hi * c_q)
        return Interval(self.hi * c_q, self.lo * c_q)


def dot(a: list[Q] | tuple[Q, ...], b: list[Q] | tuple[Q, ...]) -> Q:
    if len(a) != len(b):
        raise ValueError("vector length mismatch in dot product")
    acc = Q(0)
    for x, y in zip(a, b):
        acc += to_q(x) * to_q(y)
    return acc


def cross(a: list[Q] | tuple[Q, ...], b: list[Q] | tuple[Q, ...]) -> list[Q]:
    if len(a) != 3 or len(b) != 3:
        raise ValueError("cross product requires 3-vectors")
    ax, ay, az = to_q(a[0]), to_q(a[1]), to_q(a[2])
    bx, by, bz = to_q(b[0]), to_q(b[1]), to_q(b[2])
    return [ay * bz - az * by, az * bx - ax * bz, ax * by - ay * bx]


def validate_square_matrix(mat: list[list[Any]]) -> list[list[Q]]:
    if not isinstance(mat, list) or not mat:
        raise ValueError("expected non-empty square matrix")
    n = len(mat)
    out: list[list[Q]] = []
    for row in mat:
        if not isinstance(row, list) or len(row) != n:
            raise ValueError("matrix is not square")
        out.append([to_q(v) for v in row])
    return out


def validate_symmetric_matrix(mat: list[list[Any]]) -> list[list[Q]]:
    qmat = validate_square_matrix(mat)
    n = len(qmat)
    for i in range(n):
        for j in range(i + 1, n):
            if qmat[i][j] != qmat[j][i]:
                raise ValueError(f"matrix is not symmetric at ({i}, {j})")
    return qmat


def mat_mul(a: list[list[Q]], b: list[list[Q]]) -> list[list[Q]]:
    n = len(a)
    m = len(b[0])
    k_len = len(b)
    if any(len(row) != k_len for row in a):
        raise ValueError("incompatible matrix dimensions")
    out = [[Q(0) for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for k in range(k_len):
            aik = a[i][k]
            if aik == 0:
                continue
            for j in range(m):
                out[i][j] += aik * b[k][j]
    return out


def mat_transpose(a: list[list[Q]]) -> list[list[Q]]:
    n = len(a)
    m = len(a[0])
    return [[a[i][j] for i in range(n)] for j in range(m)]


def congruence_transform(h_mat: list[list[Q]], p_mat: list[list[Q]]) -> list[list[Q]]:
    """Compute exact P^T H P."""
    return mat_mul(mat_transpose(p_mat), mat_mul(h_mat, p_mat))


def bareiss_det(mat: list[list[Any]]) -> Q:
    """Exact fraction-free Bareiss determinant over Q via cleared row denominators."""
    qmat = validate_square_matrix(mat)
    n = len(qmat)
    row_dens: list[int] = []
    a: list[list[int]] = []
    for i in range(n):
        lcm_d = 1
        for val in qmat[i]:
            lcm_d = math.lcm(lcm_d, val.denominator)
        row_dens.append(lcm_d)
        a.append([val.numerator * (lcm_d // val.denominator) for val in qmat[i]])

    denom_prod = 1
    for d in row_dens:
        denom_prod *= d

    sign = 1
    prev_pivot = 1
    for k in range(n):
        pivot = -1
        for r in range(k, n):
            if a[r][k] != 0:
                pivot = r
                break
        if pivot == -1:
            return Q(0)
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        piv_val = a[k][k]
        for i in range(k + 1, n):
            aik = a[i][k]
            for j in range(k + 1, n):
                num = a[i][j] * piv_val - aik * a[k][j]
                if num % prev_pivot != 0:
                    raise ValueError("Bareiss exact-division invariant violated")
                a[i][j] = num // prev_pivot
            a[i][k] = 0
        prev_pivot = piv_val

    return Q(sign * a[n - 1][n - 1], denom_prod)


def _swap_row_col(a: list[list[Q]], p_mat: list[list[Q]], u: int, v: int) -> None:
    """Apply symmetric swap E^T A E and P <- P E."""
    if u == v:
        return
    n = len(a)
    a[u], a[v] = a[v], a[u]
    for i in range(n):
        a[i][u], a[i][v] = a[i][v], a[i][u]
        p_mat[i][u], p_mat[i][v] = p_mat[i][v], p_mat[i][u]


def congruent_diagonalize(h_mat: list[list[Any]]) -> dict[str, Any]:
    """Exact Lagrange congruent diagonalization over Q: P^T H P = diag(d), |det(P)| = 1.

    Handles all symmetric rational matrices: positive definite, semidefinite,
    indefinite, rank-deficient, and zero-diagonal hyperbolic blocks.
    """
    h = validate_symmetric_matrix(h_mat)
    n = len(h)
    a = [row[:] for row in h]
    p_mat = [[Q(1) if i == j else Q(0) for j in range(n)] for i in range(n)]

    k = 0
    while k < n:
        piv = -1
        for idx in range(k, n):
            if a[idx][idx] != 0:
                piv = idx
                break
        if piv != -1:
            _swap_row_col(a, p_mat, k, piv)
        else:
            found_pair: tuple[int, int] | None = None
            for r in range(k, n):
                for c in range(r + 1, n):
                    if a[r][c] != 0:
                        found_pair = (r, c)
                        break
                if found_pair is not None:
                    break
            if found_pair is None:
                break
            r_idx, c_idx = found_pair
            _swap_row_col(a, p_mat, k, r_idx)
            _swap_row_col(a, p_mat, k + 1, c_idx)
            # Unimodular step: col k <- col k + col (k+1), row k <- row k + row (k+1).
            # Turns [[0, b], [b, 0]] into [[2b, b], [b, 0]] with 2b != 0.
            for i in range(n):
                p_mat[i][k] += p_mat[i][k + 1]
                a[i][k] += a[i][k + 1]
            for j in range(n):
                a[k][j] += a[k + 1][j]

        akk = a[k][k]
        if akk == 0:
            raise ValueError("unexpected zero pivot after hyperbolic lift")

        for i in range(k + 1, n):
            if a[i][k] == 0:
                continue
            alpha = -a[i][k] / akk
            for r in range(n):
                p_mat[r][i] += alpha * p_mat[r][k]
            for j in range(k, n):
                a[i][j] += alpha * a[k][j]
            for j in range(k, n):
                a[j][i] += alpha * a[j][k]
        k += 1

    diag = [a[i][i] for i in range(n)]

    # Independent zero-trust post-check of congruence identity and unimodularity.
    check = congruence_transform(h, p_mat)
    for i in range(n):
        for j in range(n):
            expected = diag[i] if i == j else Q(0)
            if check[i][j] != expected:
                raise ValueError(f"congruence residual nonzero at ({i}, {j})")

    det_p = bareiss_det(p_mat)
    if det_p != Q(1) and det_p != Q(-1):
        raise ValueError(f"congruence matrix not unimodular: det(P) = {det_p}")

    det_diag = Q(1)
    n_pos = 0
    n_zero = 0
    n_neg = 0
    for d in diag:
        det_diag *= d
        if d > 0:
            n_pos += 1
        elif d < 0:
            n_neg += 1
        else:
            n_zero += 1

    det_h = bareiss_det(h)
    if det_h != det_diag:
        raise ValueError("Bareiss determinant disagrees with diagonal product")

    return {
        "diag": diag,
        "P": p_mat,
        "det_P": det_p,
        "det_H": det_h,
        "inertia": (n_pos, n_zero, n_neg),
        "morse_index": n_neg,
    }


def certify_morse_box(
    h_mid: list[list[Any]],
    h_lo: list[list[Any]],
    h_hi: list[list[Any]],
) -> dict[str, Any]:
    """Exact interval-box Sylvester-Gershgorin Morse-index certification.

    Diagonalizes H_mid exactly over Q by unimodular P, forms the interval matrix
    B(X) = P^T H(X) P in exact rational interval arithmetic, and applies Gershgorin
    disc bounds. Returns status='UNDECIDED' (morse_index=None) if any disc straddles 0.
    """
    mid = validate_symmetric_matrix(h_mid)
    lo = validate_symmetric_matrix(h_lo)
    hi = validate_symmetric_matrix(h_hi)
    n = len(mid)
    if len(lo) != n or len(hi) != n:
        raise ValueError("box matrix dimension mismatch")

    iv: list[list[Interval]] = []
    for i in range(n):
        row_iv: list[Interval] = []
        for j in range(n):
            if not (lo[i][j] <= mid[i][j] <= hi[i][j]):
                raise ValueError(f"midpoint outside interval at ({i}, {j})")
            row_iv.append(Interval(lo[i][j], hi[i][j]))
        iv.append(row_iv)

    mid_res = congruent_diagonalize(mid)
    p_mat = mid_res["P"]

    # B_ij(X) = sum_{r, c} (P_{r, i} * P_{c, j}) * H_{r, c}(X)
    b_iv: list[list[Interval]] = []
    for i in range(n):
        b_row: list[Interval] = []
        for j in range(n):
            acc = Interval(Q(0), Q(0))
            for r in range(n):
                pri = p_mat[r][i]
                if pri == 0:
                    continue
                for c in range(n):
                    pcj = p_mat[c][j]
                    if pcj == 0:
                        continue
                    acc = acc.add(iv[r][c].scale(pri * pcj))
            b_row.append(acc)
        b_iv.append(b_row)

    discs: list[tuple[Q, Q]] = []
    n_pos = 0
    n_neg = 0
    undecided = False
    for i in range(n):
        rad = Q(0)
        for j in range(n):
            if j != i:
                rad += b_iv[i][j].mag()
        d_lo = b_iv[i][i].lo - rad
        d_hi = b_iv[i][i].hi + rad
        discs.append((d_lo, d_hi))
        if d_hi < 0:
            n_neg += 1
        elif d_lo > 0:
            n_pos += 1
        else:
            undecided = True

    if undecided:
        return {
            "status": "UNDECIDED",
            "inertia": None,
            "morse_index": None,
            "discs": discs,
            "mid_inertia": mid_res["inertia"],
        }
    return {
        "status": "CERTIFIED",
        "inertia": (n_pos, 0, n_neg),
        "morse_index": n_neg,
        "discs": discs,
        "mid_inertia": mid_res["inertia"],
    }


def float64_jacobi_eigs(h_mat: list[list[Q]], max_sweeps: int = 80) -> list[float]:
    """Pure-stdlib IEEE-754 float64 cyclic Jacobi symmetric eigensolver for baseline comparison."""
    n = len(h_mat)
    a = [[float(h_mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                abs_apq = abs(apq)
                if abs_apq > max_off:
                    max_off = abs_apq
                if abs_apq == 0.0:
                    continue
                app = a[p][p]
                aqq = a[q][q]
                if abs_apq <= 1e-18 * (abs(app) + abs(aqq)):
                    continue
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r == p or r == q:
                        continue
                    arp = a[r][p]
                    arq = a[r][q]
                    nrp = c * arp - s * arq
                    nrq = s * arp + c * arq
                    a[r][p] = nrp
                    a[p][r] = nrp
                    a[r][q] = nrq
                    a[q][r] = nrq
        if max_off == 0.0:
            break
    return sorted(a[i][i] for i in range(n))


def float64_classify_inertia(eigs: list[float], tol: float = 0.0) -> tuple[int, int, int]:
    """Classify float64 eigenvalues into (n_pos, n_zero, n_neg) with threshold tol."""
    n_pos = sum(1 for v in eigs if v > tol)
    n_neg = sum(1 for v in eigs if v < -tol)
    n_zero = len(eigs) - n_pos - n_neg
    return (n_pos, n_zero, n_neg)


# ---------------------------------------------------------------------------
# optifab Stewart-platform / hexapod geometry & exact tangent stiffness bridge
# ---------------------------------------------------------------------------

def poses_frame(chart: int, u: list[Q] | tuple[Q, ...]) -> tuple[list[list[Q]], list[Q]]:
    """Exact stereographic SO(3) rotation and unit quaternion matching optifab poses.py.

    chart=0 uses sign=+1; chart=1 uses sign=-1.
    Returns (rotation_3x3, quaternion_4 = [s, vx, vy, vz]).
    """
    if type(chart) is not int or chart not in (0, 1) or len(u) != 3:
        raise ValueError("chart must be 0 or 1 and u must have length 3")
    uq = [to_q(t) for t in u]
    sign = 1 - 2 * chart
    r = dot(uq, uq)
    k = Q(2) / (1 + r)
    s = sign * (1 - r) * k / 2
    x, y, z = [k * t for t in uq]
    rotation = [
        [1 - 2 * (y * y + z * z), 2 * (x * y - s * z), 2 * (x * z + s * y)],
        [2 * (x * y + s * z), 1 - 2 * (x * x + z * z), 2 * (y * z - s * x)],
        [2 * (x * z - s * y), 2 * (y * z + s * x), 1 - 2 * (x * x + y * y)],
    ]
    return rotation, [s, x, y, z]


def tripod_legs(beta: list[Q], height: Q, noise: bool = False) -> list[tuple[list[Q], list[Q], Q]]:
    """Construct the exact 6-bar tripod hexapod legs from optifab poses.py."""
    base = [[Q(3 * x - 1) for x in e] for e in BASIS]
    h = to_q(height)
    legs: list[tuple[list[Q], list[Q], Q]] = []
    for j in range(3):
        bj = to_q(beta[j])
        b = [bj * x for x in base[j]]
        for i, a in enumerate(base):
            if i == j:
                continue
            d = [y + h - x for x, y in zip(a, b)]
            legs.append((a, b, dot(d, d)))
    if noise:
        errs = (1, -2, 3, -4, 5, -6)
        legs = [(a, b, l2 + Q(err, 10**6)) for (a, b, l2), err in zip(legs, errs)]
    return legs


def dietmaier_legs(noise: bool = False) -> list[tuple[list[Q], list[Q], Q]]:
    """Construct the exact Dietmaier 40-pose hexapod legs."""
    legs: list[tuple[list[Q], list[Q], Q]] = []
    for row in DIETMAIER_RAW:
        vals = [Q(s) for s in row]
        legs.append((vals[:3], vals[3:6], vals[6]))
    if noise:
        errs = (1, -2, 3, -4, 5, -6)
        legs = [(a, b, l2 + Q(err, 10**6)) for (a, b, l2), err in zip(legs, errs)]
    return legs


def hexapod_stiffness_matrix(
    legs: list[tuple[list[Q], list[Q], Q]],
    chart: int,
    state: list[Q],
    axial_stiffness: list[Q] | None = None,
    force_density: list[Q] | None = None,
) -> tuple[list[list[Q]], list[list[Q]], list[Q]]:
    """Compute exact rational 6x6 tangent stiffness matrix H = K_mat + K_geo.

    In spatial twist coordinates xi = (omega, v) in Q^6:
      K_mat = sum_i (k_i / l_i^2) w_i w_i^T,  w_i = (r_i x d_i, d_i)
      K_geo = sum_i tau_i (M_i - (1 / l_i^2) w_i w_i^T)
    where tau_i = f_i / l_i is the exact rational axial force density (tension > 0,
    compression < 0), and M_i is the exact rational Hessian of (1/2) ||d_i||^2
    under R(t) = exp(t [omega]_x) R, p(t) = p + t v.

    When force_density is None (all zero) and axial_stiffness is None (all 1),
    H equals K_mat = W^T diag(1/l_i^2) W, matching optifab poses.py verbatim.
    """
    if len(legs) != 6 or len(state) != 6:
        raise ValueError("hexapod requires 6 legs and 6 state coordinates")
    st = [to_q(x) for x in state]
    rot, _ = poses_frame(chart, st[:3])
    ks = [Q(1)] * 6 if axial_stiffness is None else [to_q(v) for v in axial_stiffness]
    taus = [Q(0)] * 6 if force_density is None else [to_q(v) for v in force_density]
    if len(ks) != 6 or len(taus) != 6:
        raise ValueError("axial_stiffness and force_density must have length 6")

    h_mat = [[Q(0) for _ in range(6)] for _ in range(6)]
    w_rows: list[list[Q]] = []
    residuals: list[Q] = []
    for (a, b, l2_raw), k_i, tau_i in zip(legs, ks, taus):
        l2 = to_q(l2_raw)
        if l2 <= 0:
            raise ValueError("leg squared length must be strictly positive")
        r_vec = [dot(row, b) for row in rot]
        d_vec = [r_vec[c] + st[3 + c] - to_q(a[c]) for c in range(3)]
        residuals.append(dot(d_vec, d_vec) - l2)
        w = cross(r_vec, d_vec) + d_vec
        w_rows.append(w)

        mat_coeff = (k_i - tau_i) / l2
        for p in range(6):
            for q in range(6):
                h_mat[p][q] += mat_coeff * w[p] * w[q]

        if tau_i != 0:
            rr = dot(r_vec, r_vec)
            dr = dot(d_vec, r_vec)
            # omega-omega block: (||r||^2 - d.r) I - r r^T + (d r^T + r d^T)/2
            for p in range(3):
                for q in range(3):
                    val = -r_vec[p] * r_vec[q] + (d_vec[p] * r_vec[q] + r_vec[p] * d_vec[q]) / 2
                    if p == q:
                        val += rr - dr
                    h_mat[p][q] += tau_i * val
            # omega-v block: [r]_x  (since v . (omega x r) = omega . (r x v) = omega^T [r]_x v)
            rx, ry, rz = r_vec
            skew_r = (
                (Q(0), -rz, ry),
                (rz, Q(0), -rx),
                (-ry, rx, Q(0)),
            )
            for p in range(3):
                for q in range(3):
                    h_mat[p][3 + q] += tau_i * skew_r[p][q]
                    h_mat[3 + q][p] += tau_i * skew_r[p][q]
            # v-v block: I_3
            for p in range(3):
                h_mat[3 + p][3 + p] += tau_i

    return h_mat, w_rows, residuals


# ---------------------------------------------------------------------------
# Al-Biruni Ifrad al-Maqal fi Amr al-Zilal involution & stereographic isomorphism
# ---------------------------------------------------------------------------

def biruni_shadow_dual(s: Any, h: Any) -> Q:
    """Al-Biruni two-shadow involution: level shadow s <-> inverted shadow s' = h^2 / s.

    Defined strictly for gnomon h > 0 and nonzero shadow s != 0.
    At s = 0 (horizon/zenith limit), the dual shadow diverges (pole singularity).
    """
    sq = to_q(s)
    hq = to_q(h)
    if hq <= 0:
        raise ValueError("gnomon height h must be strictly positive")
    if sq == 0:
        raise ValueError("POLE_SINGULARITY: zero shadow has unbounded dual")
    return (hq * hq) / sq


def biruni_2d_involution(u: Any, v: Any, h: Any = Q(1)) -> tuple[Q, Q]:
    """2D exact rational circle inversion generalizing al-Biruni's shadow involution.

    Maps (u, v) -> (h^2 u / R, h^2 v / R) with R = u^2 + v^2 > 0.
    Restricts on the meridian v = 0 to s -> h^2 / s.
    """
    uq, vq, hq = to_q(u), to_q(v), to_q(h)
    if hq <= 0:
        raise ValueError("gnomon scale h must be strictly positive")
    r = uq * uq + vq * vq
    if r == 0:
        raise ValueError("POLE_SINGULARITY: stereographic origin (0, 0) maps to infinity")
    h2 = hq * hq
    return (h2 * uq / r, h2 * vq / r)


def biruni_3d_involution(u: list[Any] | tuple[Any, ...], h: Any = Q(1)) -> list[Q]:
    """3D exact rational sphere inversion u -> (h^2 / ||u||^2) u.

    At h = 1, this is the exact transition map between chart=0 and chart=1 of
    optifab poses.py's SO(3) stereographic quaternion atlas.
    """
    if len(u) != 3:
        raise ValueError("3D involution requires a 3-vector")
    uq = [to_q(t) for t in u]
    hq = to_q(h)
    if hq <= 0:
        raise ValueError("gnomon scale h must be strictly positive")
    r = dot(uq, uq)
    if r == 0:
        raise ValueError("POLE_SINGULARITY: origin (0, 0, 0) maps to infinity")
    scale = (hq * hq) / r
    return [scale * t for t in uq]


def stereographic_normal(u: Any, v: Any, h: Any = Q(1)) -> tuple[Q, Q, Q]:
    """Exact rational inverse stereographic map Phi_h: Q^2 -> S^2.

    Phi_h(u, v) = (2 h u / (h^2 + R), 2 h v / (h^2 + R), (h^2 - R) / (h^2 + R))
    with R = u^2 + v^2. At h = 1, matches optifab optics.py geometry() verbatim.
    """
    uq, vq, hq = to_q(u), to_q(v), to_q(h)
    if hq <= 0:
        raise ValueError("gnomon scale h must be strictly positive")
    r = uq * uq + vq * vq
    h2 = hq * hq
    denom = h2 + r
    return (2 * hq * uq / denom, 2 * hq * vq / denom, (h2 - r) / denom)


def optics_focused_residual(x: Q, y: Q, u: Q, v: Q, t: Q, h_opt: Q) -> tuple[Q, Q, Q, Q]:
    """Exact two-mirror reflection residual F(x, y, u, v; t, h) from optifab optics.py."""
    r = u * u + v * v
    d = 1 + r
    a = 4 * h_opt - 2 - (4 * h_opt + 2) * r
    return (
        x * d - 2 * u,
        y * d - 2 * v,
        t * (-1 + 6 * r - r * r) + u * a,
        v * a,
    )


def optics_spherical_incidence(x: Q, y: Q, u: Q, v: Q, t: Q, h_opt: Q) -> tuple[Q, Q]:
    """Exact inward-normal dot products at spherical mirror q = (nx, ny, 3 + nz)."""
    nx, ny, nz = stereographic_normal(u, v, Q(1))
    px, py, pz = x, y, (x * x + y * y) / 4
    qx, qy, qz = nx, ny, Q(3) + nz
    inward = (-nx, -ny, -nz)
    to_p = (px - qx, py - qy, pz - qz)
    to_target = (t - qx, -qy, Q(3) + h_opt - qz)
    return (dot(inward, to_p), dot(inward, to_target))


# ---------------------------------------------------------------------------
# Deterministic witness generators & empirical benchmarks
# ---------------------------------------------------------------------------

def _unimodular_transform(n: int, seed: int) -> list[list[Q]]:
    """Generate a deterministic unimodular integer matrix Q in GL_n(Z), |det Q| = 1."""
    q_mat = [[Q(1) if i == j else Q(0) for j in range(n)] for i in range(n)]
    state = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    for step in range(2 * n):
        state = (state * 1103515245 + 12345) & 0x7FFFFFFF
        i = state % n
        state = (state * 1103515245 + 12345) & 0x7FFFFFFF
        j = (i + 1 + (state % (n - 1))) % n
        state = (state * 1103515245 + 12345) & 0x7FFFFFFF
        coeff = Q((state % 5) - 2)
        if coeff == 0:
            coeff = Q(1) if (step % 2 == 0) else Q(-1)
        for r in range(n):
            q_mat[r][i] += coeff * q_mat[r][j]
    return q_mat


def _random_symmetric_null(n: int, count: int) -> list[dict[str, Any]]:
    """Deterministic matched null of symmetric rational matrices across inertia regimes."""
    cases: list[dict[str, Any]] = []
    state = 20261214
    for idx in range(count):
        regime = idx % 4
        if regime == 0:
            # General indefinite / PD integer symmetric matrix
            m = [[Q(0) for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(i, n):
                    state = (state * 1103515245 + 12345) & 0x7FFFFFFF
                    val = Q((state % 19) - 9, (state % 3) + 1)
                    m[i][j] = val
                    m[j][i] = val
            label = f"null_general_{idx:02d}"
        elif regime == 1:
            # Zero-diagonal hyperbolic / alternating block matrix (tests Case 2 lift!)
            m = [[Q(0) for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    state = (state * 1103515245 + 12345) & 0x7FFFFFFF
                    val = Q((state % 11) - 5)
                    if j == i + 1 and val == 0:
                        val = Q(1)
                    m[i][j] = val
                    m[j][i] = val
            label = f"null_zero_diag_{idx:02d}"
        elif regime == 2:
            # Rank-deficient symmetric matrix (rank r in {2, 3, 4, 5})
            rank = 2 + (idx % 4)
            m = [[Q(0) for _ in range(n)] for _ in range(n)]
            for k in range(rank):
                vec: list[Q] = []
                for _ in range(n):
                    state = (state * 1103515245 + 12345) & 0x7FFFFFFF
                    vec.append(Q((state % 7) - 3))
                sgn = Q(1) if (k % 2 == 0) else Q(-1)
                for i in range(n):
                    for j in range(n):
                        m[i][j] += sgn * vec[i] * vec[j]
            label = f"null_rank_def_{idx:02d}"
        else:
            # Ill-conditioned near-singular matrix: U^T diag(1, 1, 1, 1, 1, +/-10^-k) U
            exp = 8 + (idx % 9)
            sgn = Q(-1) if ((idx // 4) % 2 == 1) else Q(1)
            d_vals = [Q(1), Q(2), Q(3), Q(5), Q(7), sgn * Q(1, 10**exp)]
            base_d = [[d_vals[i] if i == j else Q(0) for j in range(n)] for i in range(n)]
            u_mat = _unimodular_transform(n, 700 + idx)
            m = congruence_transform(base_d, u_mat)
            label = f"null_illcond_{idx:02d}"
        q_cong = _unimodular_transform(n, 100 + idx)
        cases.append({"name": label, "regime": regime, "H": m, "Q": q_cong})
    return cases


def build_full_study_data() -> dict[str, Any]:
    """Run all exact-Q hexapod Morse, box-Gershgorin, null, and al-Biruni benchmarks."""
    t0_exact = time.perf_counter()

    # 1. optifab pose families + near-singular stress sweep + preloaded buckling sweep
    pose_cases: list[dict[str, Any]] = []

    nominal_state_9_5 = [Q(0), Q(0), Q(0), Q(9, 5), Q(9, 5), Q(9, 5)]
    nominal_state_3 = [Q(0), Q(0), Q(0), Q(3), Q(3), Q(3)]

    named_specs: list[tuple[str, list[tuple[list[Q], list[Q], Q]], int, list[Q], list[Q] | None]] = [
        ("balanced", tripod_legs([Q(-7, 10)] * 3, Q(9, 5), False), 0, nominal_state_9_5, None),
        ("noisy", tripod_legs([Q(-7, 10)] * 3, Q(9, 5), True), 0, nominal_state_9_5, None),
        ("near_1e3", tripod_legs([Q(799, 1000), Q(-2, 5), Q(-2, 5)], Q(3), False), 0, nominal_state_3, None),
        ("near_1e6", tripod_legs([Q(4, 5) - Q(1, 10**6), Q(-2, 5), Q(-2, 5)], Q(3), False), 0, nominal_state_3, None),
        ("near_1e8", tripod_legs([Q(4, 5) - Q(1, 10**8), Q(-2, 5), Q(-2, 5)], Q(3), False), 0, nominal_state_3, None),
        ("near_1e10", tripod_legs([Q(4, 5) - Q(1, 10**10), Q(-2, 5), Q(-2, 5)], Q(3), False), 0, nominal_state_3, None),
        ("near_1e12", tripod_legs([Q(4, 5) - Q(1, 10**12), Q(-2, 5), Q(-2, 5)], Q(3), False), 0, nominal_state_3, None),
        ("near_1e14", tripod_legs([Q(4, 5) - Q(1, 10**14), Q(-2, 5), Q(-2, 5)], Q(3), False), 0, nominal_state_3, None),
        ("singular_control", tripod_legs([Q(4, 5), Q(-2, 5), Q(-2, 5)], Q(3), False), 0, nominal_state_3, None),
        # Preloaded tangent stiffness transitions (sign along null/soft modes depends on pose geometry)
        (
            "singular_tension_1e18",
            tripod_legs([Q(4, 5), Q(-2, 5), Q(-2, 5)], Q(3), False),
            0,
            nominal_state_3,
            [Q(1, 10**18)] * 6,
        ),
        (
            "singular_compress_1e18",
            tripod_legs([Q(4, 5), Q(-2, 5), Q(-2, 5)], Q(3), False),
            0,
            nominal_state_3,
            [Q(-1, 10**18)] * 6,
        ),
        (
            "near_buckled_compress",
            tripod_legs([Q(799, 1000), Q(-2, 5), Q(-2, 5)], Q(3), False),
            0,
            nominal_state_3,
            [Q(-1, 50)] * 6,
        ),
        (
            "balanced_heavy_compress",
            tripod_legs([Q(-7, 10)] * 3, Q(9, 5), False),
            0,
            nominal_state_9_5,
            [Q(-1, 2)] * 6,
        ),
        # Dietmaier reference fixture at chart-0 pose (1/5, -1/7, 1/9, 1/2, -1/4, 9/10)
        (
            "dietmaier_probe",
            dietmaier_legs(False),
            0,
            [Q(1, 5), Q(-1, 7), Q(1, 9), Q(1, 2), Q(-1, 4), Q(9, 10)],
            None,
        ),
        (
            "dietmaier_noisy_probe",
            dietmaier_legs(True),
            0,
            [Q(1, 5), Q(-1, 7), Q(1, 9), Q(1, 2), Q(-1, 4), Q(9, 10)],
            None,
        ),
    ]

    f64_pose_discrepancies = 0
    f64_pose_tol_discrepancies = 0
    t_f64_acc = 0.0
    for idx, (name, legs, chart, state, taus) in enumerate(named_specs):
        h_mat, w_rows, _ = hexapod_stiffness_matrix(legs, chart, state, None, taus)
        # Verify singular_control has FLEX in exact nullspace of W and H
        if name == "singular_control":
            for row in w_rows:
                if dot(row, [Q(v) for v in FLEX]) != 0:
                    raise ValueError("singular_control missing expected FLEX null vector")
        res = congruent_diagonalize(h_mat)
        q_cong = _unimodular_transform(6, 50 + idx)
        h_cong = congruence_transform(h_mat, q_cong)
        res_cong = congruent_diagonalize(h_cong)
        if res_cong["inertia"] != res["inertia"]:
            raise ValueError(f"Sylvester invariance failed on {name}")

        t_f0 = time.perf_counter()
        eigs = float64_jacobi_eigs(h_mat)
        t_f64_acc += time.perf_counter() - t_f0
        f_inertia_raw = float64_classify_inertia(eigs, tol=0.0)
        scale_h = max(abs(e) for e in eigs) if eigs else 1.0
        f_inertia_tol = float64_classify_inertia(eigs, tol=1e-12 * max(scale_h, 1.0))
        raw_mismatch = f_inertia_raw != res["inertia"]
        tol_mismatch = f_inertia_tol != res["inertia"]
        if raw_mismatch:
            f64_pose_discrepancies += 1
        if tol_mismatch:
            f64_pose_tol_discrepancies += 1

        pose_cases.append(
            {
                "name": name,
                "H": h_mat,
                "Q_cong": q_cong,
                "inertia": list(res["inertia"]),
                "morse_index": res["morse_index"],
                "det_H": res["det_H"],
                "diag": res["diag"],
                "float64_min_eig": f"{eigs[0]:.6e}",
                "float64_raw_inertia": list(f_inertia_raw),
                "float64_tol1e12_inertia": list(f_inertia_tol),
                "float64_raw_mismatch": raw_mismatch,
                "float64_tol1e12_mismatch": tol_mismatch,
            }
        )

    # 2. Interval-box Sylvester-Gershgorin certification cases (including honest UNDECIDED)
    box_cases: list[dict[str, Any]] = []
    box_specs = [
        ("box_balanced_tight", pose_cases[0]["H"], Q(1, 10**6), "CERTIFIED"),
        ("box_near_1e3_tight", pose_cases[2]["H"], Q(1, 10**10), "CERTIFIED"),
        ("box_buckled_tight", pose_cases[11]["H"], Q(1, 10**8), "CERTIFIED"),
        ("box_singular_undecided", pose_cases[8]["H"], Q(1, 10**12), "UNDECIDED"),
        ("box_near_1e3_wide_undecided", pose_cases[2]["H"], Q(1, 100), "UNDECIDED"),
    ]
    for bname, h_mid, rad, expected_status in box_specs:
        h_lo = [[v - rad for v in row] for row in h_mid]
        h_hi = [[v + rad for v in row] for row in h_mid]
        bres = certify_morse_box(h_mid, h_lo, h_hi)
        if bres["status"] != expected_status:
            raise ValueError(f"box {bname}: expected {expected_status}, got {bres['status']}")
        box_cases.append(
            {
                "name": bname,
                "H_mid": h_mid,
                "rad": rad,
                "status": bres["status"],
                "inertia": None if bres["inertia"] is None else list(bres["inertia"]),
                "morse_index": bres["morse_index"],
            }
        )

    # 3. Matched random symmetric-matrix null (60 cases)
    null_raw = _random_symmetric_null(6, 60)
    null_cases: list[dict[str, Any]] = []
    null_f64_raw_mismatch = 0
    null_f64_tol_mismatch = 0
    for item in null_raw:
        h_m = item["H"]
        q_m = item["Q"]
        r1 = congruent_diagonalize(h_m)
        r2 = congruent_diagonalize(congruence_transform(h_m, q_m))
        if r1["inertia"] != r2["inertia"]:
            raise ValueError(f"null Sylvester invariance failed on {item['name']}")
        t_f0 = time.perf_counter()
        eigs = float64_jacobi_eigs(h_m)
        t_f64_acc += time.perf_counter() - t_f0
        f_raw = float64_classify_inertia(eigs, tol=0.0)
        scale_h = max(abs(e) for e in eigs) if eigs else 1.0
        f_tol = float64_classify_inertia(eigs, tol=1e-12 * max(scale_h, 1.0))
        if f_raw != r1["inertia"]:
            null_f64_raw_mismatch += 1
        if f_tol != r1["inertia"]:
            null_f64_tol_mismatch += 1
        null_cases.append(
            {
                "name": item["name"],
                "regime": item["regime"],
                "H": h_m,
                "Q_cong": q_m,
                "inertia": list(r1["inertia"]),
                "morse_index": r1["morse_index"],
            }
        )

    # 4. Al-Biruni two-shadow involution (100 1D pairs + 100 2D stereographic + 40 3D chart switches)
    biruni_1d: list[dict[str, Any]] = []
    for i in range(1, 101):
        # Mix integer gnomons (12 digits = al-Biruni's standard 12-finger gnomon, 7 feet, 60 sexagesimal, 1 unit)
        h_choices = (Q(1), Q(12), Q(7), Q(60), Q(3, 2))
        h_val = h_choices[i % len(h_choices)]
        if i == 1:
            s_val = h_val  # exact 45-degree fixed point
        elif i % 3 == 0:
            s_val = h_val * Q(i, i + 7)  # s < h (steep altitude, s' > h)
        else:
            s_val = h_val * Q(i + 5, (i % 13) + 1)  # s > h (low altitude, s' < h)
        s_dual = biruni_shadow_dual(s_val, h_val)
        if s_val * s_dual != h_val * h_val:
            raise ValueError("al-Biruni shadow product identity failed")
        if biruni_shadow_dual(s_dual, h_val) != s_val:
            raise ValueError("al-Biruni shadow double involution failed")
        biruni_1d.append({"s": s_val, "h": h_val, "s_dual": s_dual})

    # 100 exact rational 2D stereographic test points spanning northern physical cap,
    # intermediate cap, exact equator (r = h^2), and southern backside hemisphere (r > h^2).
    biruni_2d: list[dict[str, Any]] = []
    pyth_pairs = ((3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29))
    for i in range(100):
        h_val = Q(1) if i < 75 else Q((i % 5) + 1, 2)
        if i < 25:
            # Physical northern cap of optifab optics.py: r <= 4/25
            u_val = Q((i % 7) - 3, 25)
            v_val = Q(((i // 7) + 1), 25)
            if u_val == 0 and v_val == 0:
                u_val = Q(1, 25)
        elif i < 50:
            # Southern backside hemisphere: r > h^2 (matching optics.py "back" branch)
            u_val = h_val * Q(-((i - 25) + 2), 1)
            v_val = h_val * Q((i % 5) - 2, 3)
        elif i < 65:
            # Exact equator circle R = h^2 using rational Pythagorean triples!
            pa, pb, pc = pyth_pairs[i % len(pyth_pairs)]
            sgn_u = -1 if (i % 2 == 1) else 1
            sgn_v = -1 if ((i // 2) % 2 == 1) else 1
            u_val = h_val * Q(sgn_u * pa, pc)
            v_val = h_val * Q(sgn_v * pb, pc)
        else:
            # General rational points across both hemispheres
            u_val = h_val * Q(((i * 7) % 19) - 9, (i % 7) + 2)
            v_val = h_val * Q(((i * 11) % 17) - 8, (i % 5) + 2)
            if u_val == 0 and v_val == 0:
                u_val = h_val * Q(1, 3)
        r_val = u_val * u_val + v_val * v_val
        u_inv, v_inv = biruni_2d_involution(u_val, v_val, h_val)
        n1 = stereographic_normal(u_val, v_val, h_val)
        n2 = stereographic_normal(u_inv, v_inv, h_val)
        if dot(n1, n1) != Q(1) or dot(n2, n2) != Q(1):
            raise ValueError("stereographic unit-sphere norm failed")
        if n2[0] != n1[0] or n2[1] != n1[1] or n2[2] != -n1[2]:
            raise ValueError("stereographic pole-flip identity failed")
        u_back, v_back = biruni_2d_involution(u_inv, v_inv, h_val)
        if u_back != u_val or v_back != v_val:
            raise ValueError("2D Biruni double involution failed")
        if r_val == h_val * h_val:
            if n1[2] != 0 or u_inv != u_val or v_inv != v_val:
                raise ValueError("equator fixed-circle property failed")
            regime = "equator"
        else:
            if n1[2] * n2[2] >= 0:
                raise ValueError("off-equator opposite-hemisphere sign failed")
            regime = "north" if n1[2] > 0 else "south"
        biruni_2d.append({"u": u_val, "v": v_val, "h": h_val, "regime": regime})

    # Singular pole edge-case check (r = 0 -> POLE_SINGULARITY)
    pole_rejected = False
    try:
        biruni_2d_involution(Q(0), Q(0), Q(1))
    except ValueError as exc:
        if "POLE_SINGULARITY" in str(exc):
            pole_rejected = True
    if not pole_rejected:
        raise ValueError("origin pole was not rejected")
    n_pole = stereographic_normal(Q(0), Q(0), Q(1))
    if n_pole != (Q(0), Q(0), Q(1)):
        raise ValueError("north pole normal mismatch")

    # 40 exact rational 3D chart-switch checks for optifab poses.py SO(3) atlas
    biruni_3d: list[dict[str, Any]] = []
    for i in range(40):
        u3 = [
            Q(((i * 5 + 1) % 13) - 6, (i % 4) + 1),
            Q(((i * 7 + 2) % 11) - 5, (i % 5) + 1),
            Q(((i * 3 + 1) % 9) - 4, (i % 3) + 1),
        ]
        if dot(u3, u3) == 0:
            u3[0] = Q(1, 2)
        u3_inv = biruni_3d_involution(u3, Q(1))
        rot0, q0 = poses_frame(0, u3)
        rot1, q1 = poses_frame(1, u3_inv)
        if q0 != q1 or rot0 != rot1:
            raise ValueError("3D SO(3) chart-switch isomorphism failed")
        if dot(q0, q0) != Q(1):
            raise ValueError("unit quaternion norm failed")
        biruni_3d.append({"u": u3})

    # Honest physical symmetry-breaking check on optifab optics.py two-mirror cavity
    # Point in northern physical cap vs its Biruni pole flip in southern hemisphere:
    t_opt, h_opt = Q(125, 2197) - Q(1, 10**6), Q(1314, 2197)
    u_phys, v_phys = Q(1, 5), Q(0)
    r_phys = u_phys * u_phys
    x_phys, y_phys = (2 * u_phys) / (1 + r_phys), Q(0)
    u_flip, v_flip = biruni_2d_involution(u_phys, v_phys, Q(1))
    inc_north = optics_spherical_incidence(x_phys, y_phys, u_phys, v_phys, t_opt, h_opt)
    inc_south = optics_spherical_incidence(x_phys, y_phys, u_flip, v_flip, t_opt, h_opt)
    res_north = optics_focused_residual(x_phys, y_phys, u_phys, v_phys, t_opt, h_opt)
    res_south = optics_focused_residual(x_phys, y_phys, u_flip, v_flip, t_opt, h_opt)

    exact_elapsed_us = int(round((time.perf_counter() - t0_exact - t_f64_acc) * 1_000_000.0))
    f64_elapsed_us = int(round(t_f64_acc * 1_000_000.0))

    return {
        "pose_cases": pose_cases,
        "box_cases": box_cases,
        "null_cases": null_cases,
        "biruni_1d": biruni_1d,
        "biruni_2d": biruni_2d,
        "biruni_3d": biruni_3d,
        "optics_symmetry_break": {
            "u_north": u_phys,
            "u_south": u_flip,
            "inc_north": list(inc_north),
            "inc_south": list(inc_south),
            "res_north_2": res_north[2],
            "res_south_2": res_south[2],
            "cavity_breaks_flip": (
                all(v > 0 for v in inc_north)
                and any(v <= 0 for v in inc_south)
                and res_north[2] != res_south[2]
            ),
        },
        "telemetry": {
            "pose_case_count": len(pose_cases),
            "box_case_count": len(box_cases),
            "null_case_count": len(null_cases),
            "biruni_1d_count": len(biruni_1d),
            "biruni_2d_count": len(biruni_2d),
            "biruni_3d_count": len(biruni_3d),
            "pose_float64_raw_discrepancies": f64_pose_discrepancies,
            "pose_float64_tol1e12_discrepancies": f64_pose_tol_discrepancies,
            "null_float64_raw_discrepancies": null_f64_raw_mismatch,
            "null_float64_tol1e12_discrepancies": null_f64_tol_mismatch,
            "exact_wall_us": exact_elapsed_us,
            "float64_wall_us": f64_elapsed_us,
        },
    }
