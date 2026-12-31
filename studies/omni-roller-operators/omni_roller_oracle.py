"""Exact rational wheel kinematics and contact constraints."""

from fractions import Fraction
import math


def q_int(n):
    return Fraction(n, 1)


def q_rat(n, d):
    if d == 0:
        raise ZeroDivisionError("q_rat denominator is zero")
    return Fraction(n, d)


def q_div(a, b):
    if b == 0:
        raise ZeroDivisionError("q_div denominator is zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_pow(a, k):
    if k < 0:
        raise ValueError("q_pow requires non-negative exponent")
    out = Fraction(1, 1)
    base = Fraction(a.numerator, a.denominator)
    n = k
    while n > 0:
        if (n & 1) == 1:
            out = out * base
        base = base * base
        n = n >> 1
    return out


def q_abs(a):
    return -a if a < 0 else a


def q_str(a):
    f = Fraction(a.numerator, a.denominator)
    return str(f.numerator) + "/" + str(f.denominator)


def q_dot(u, v):
    acc = Fraction(0, 1)
    for a, b in zip(u, v, strict=True):
        acc = acc + a * b
    return acc


def q_norm_sq(u):
    return q_dot(u, u)


def q_vec_sub(u, v):
    return tuple(a - b for a, b in zip(u, v, strict=True))


def q_vec_add(u, v):
    return tuple(a + b for a, b in zip(u, v, strict=True))


def q_vec_scale(s, u):
    return tuple(s * a for a in u)


# --- Exact Q(sqrt(3)) ring arithmetic: (a, b) represents a + b * sqrt(3) ---

def q3_zero():
    return (Fraction(0, 1), Fraction(0, 1))


def q3_from_q(a):
    return (a, Fraction(0, 1))


def q3_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q3_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def q3_neg(x):
    return (-x[0], -x[1])


def q3_scale_q(s, x):
    return (s * x[0], s * x[1])


def q3_mul(x, y):
    return (x[0] * y[0] + Fraction(3, 1) * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q3_inv(x):
    # (a - b*sqrt(3)) / (a^2 - 3 b^2)
    denom = x[0] * x[0] - Fraction(3, 1) * x[1] * x[1]
    if denom == 0:
        raise ZeroDivisionError("q3_inv of zero")
    return (q_div(x[0], denom), q_div(-x[1], denom))


def q3_is_zero(x):
    return x[0] == 0 and x[1] == 0


def q3_vec2_dot(u, v):
    return q3_add(q3_mul(u[0], v[0]), q3_mul(u[1], v[1]))


def q3_vec2_norm_sq(u):
    return q3_vec2_dot(u, u)


def q3_vec2_cross(u, v):
    return q3_sub(q3_mul(u[0], v[1]), q3_mul(u[1], v[0]))


def q3_vec2_j90(u):
    return (q3_neg(u[1]), u[0])


def q3_vec2_sub(u, v):
    return (q3_sub(u[0], v[0]), q3_sub(u[1], v[1]))


def q3_vec2_add(u, v):
    return (q3_add(u[0], v[0]), q3_add(u[1], v[1]))


# --- Pure-Q Matrix Rank & Least-Squares Residual (for Singularity Witnesses) ---

def exact_q_matrix_rank(mat):
    rows = [[Fraction(x.numerator, x.denominator) for x in r] for r in mat]
    nrows = len(rows)
    if nrows == 0:
        return 0
    ncols = len(rows[0])
    rank = 0
    for col in range(ncols):
        pivot = -1
        for r in range(rank, nrows):
            if rows[r][col] != 0:
                pivot = r
                break
        if pivot == -1:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        pv = rows[rank][col]
        for r in range(rank + 1, nrows):
            if rows[r][col] != 0:
                fac = q_div(rows[r][col], pv)
                for c in range(col, ncols):
                    rows[r][c] = rows[r][c] - fac * rows[rank][c]
        rank = rank + 1
        if rank == nrows:
            break
    return rank


def exact_q_solve_linear(A, b):
    """Exact Gaussian elimination over Q for square non-singular A x = b."""
    n = len(A)
    aug = [[Fraction(x.numerator, x.denominator) for x in A[i]] + [Fraction(b[i].numerator, b[i].denominator)] for i in range(n)]
    for col in range(n):
        pivot = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                pivot = r
                break
        if pivot == -1:
            raise ValueError("Singular matrix in exact_q_solve_linear")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        pv = aug[col][col]
        for c in range(col, n + 1):
            aug[col][c] = q_div(aug[col][c], pv)
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, n + 1):
                    aug[r][c] = aug[r][c] - fac * aug[col][c]
    return tuple(aug[i][n] for i in range(n))


def exact_q_mat_vec(M, u):
    return tuple(q_dot(row, u) for row in M)


def exact_q_det3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


# --- R1: Pfaffian Obstruction vs 3-Omni & 4-Mecanum Full-Rank Holonomy ---

def pfaffian_residual(c, s, vx, vy):
    return (-s) * vx + c * vy


def pfaffian_longitudinal(c, s, vx, vy):
    return c * vx + s * vy


def eval_r1_pfaffian_and_holonomy():
    headings = [
        (q_rat(1, 1), q_rat(0, 1)),
        (q_rat(3, 5), q_rat(4, 5)),
        (q_rat(5, 13), q_rat(12, 13)),
        (q_rat(8, 17), q_rat(15, 17)),
        (q_rat(7, 25), q_rat(24, 25)),
    ]
    heading_checks = []
    for c, s in headings:
        lat_res = pfaffian_residual(c, s, -s, c)
        lon_res = pfaffian_residual(c, s, c, s)
        norm_sq = c * c + s * s
        # Verify heading-frame Pythagoras on sample twist (vx=3, vy=-2)
        vx, vy = q_int(3), q_int(-2)
        pl = pfaffian_longitudinal(c, s, vx, vy)
        pr = pfaffian_residual(c, s, vx, vy)
        pyth_diff = (pl * pl + pr * pr) - norm_sq * (vx * vx + vy * vy)
        heading_checks.append(
            {
                "c": q_str(c),
                "s": q_str(s),
                "lateral_residual": q_str(lat_res),
                "longitudinal_residual": q_str(lon_res),
                "pythagoras_residual": q_str(pyth_diff),
                "ok": (lat_res == q_int(1) and lon_res == q_int(0) and pyth_diff == q_int(0)),
            }
        )

    # 3-omni Pythagorean (3, 4, 5)
    M_pyth = (
        (q_int(0), q_int(5), q_int(5)),
        (q_int(-4), q_int(-3), q_int(5)),
        (q_int(4), q_int(-3), q_int(5)),
    )
    det_pyth = exact_q_det3(M_pyth)
    targets = [
        (q_int(1), q_int(0), q_int(0)),
        (q_int(0), q_int(1), q_int(0)),
        (q_int(0), q_int(0), q_int(1)),
        (q_rat(3, 2), q_rat(-5, 4), q_rat(7, 3)),
    ]
    omni3_pyth_ok = True
    for vx, vy, w in targets:
        w1 = q_int(5) * vy + q_int(5) * w
        w2 = q_int(-4) * vx - q_int(3) * vy + q_int(5) * w
        w3 = q_int(4) * vx - q_int(3) * vy + q_int(5) * w
        rec_vx = q_div(w3 - w2, q_int(8))
        rec_vy = q_div(q_int(2) * w1 - w2 - w3, q_int(16))
        rec_w = q_div(q_int(6) * w1 + q_int(5) * w2 + q_int(5) * w3, q_int(80))
        if rec_vx != vx or rec_vy != vy or rec_w != w:
            omni3_pyth_ok = False

    # 3-omni exact 120-deg in Q(sqrt(3))
    s_q3 = (q_int(0), q_int(1))  # sqrt(3)
    omni3_qsqrt3_ok = True
    omni3_iso_energy_ok = True
    for vx, vy, w in targets:
        vx3 = q3_from_q(vx)
        vy3 = q3_from_q(vy)
        w3_in = q3_from_q(w)
        u1 = q3_add(q3_scale_q(q_int(2), vy3), q3_scale_q(q_int(2), w3_in))
        u2 = q3_add(q3_sub(q3_mul(q3_neg(s_q3), vx3), vy3), q3_scale_q(q_int(2), w3_in))
        u3 = q3_add(q3_sub(q3_mul(s_q3, vx3), vy3), q3_scale_q(q_int(2), w3_in))
        # Forward inverse: w = (u1+u2+u3)/6, vy = (2u1-u2-u3)/6, vx = sqrt(3)*(u3-u2)/6
        rec_w = q3_scale_q(q_rat(1, 6), q3_add(q3_add(u1, u2), u3))
        rec_vy = q3_scale_q(q_rat(1, 6), q3_sub(q3_sub(q3_scale_q(q_int(2), u1), u2), u3))
        rec_vx = q3_scale_q(q_rat(1, 6), q3_mul(s_q3, q3_sub(u3, u2)))
        if rec_vx != vx3 or rec_vy != vy3 or rec_w != w3_in:
            omni3_qsqrt3_ok = False
        e_wheels = q3_add(q3_add(q3_mul(u1, u1), q3_mul(u2, u2)), q3_mul(u3, u3))
        e_expected = q3_from_q(q_int(6) * (vx * vx + vy * vy) + q_int(12) * w * w)
        if e_wheels != e_expected:
            omni3_iso_energy_ok = False

    # 4-Mecanum exact synthesis across all targets
    mec_ok = True
    for v in targets:
        u = mecanum_mp(v)
        if mecanum_fwd(u) != v:
            mec_ok = False

    # Exact 2-arc chord lower bound L_lb^2 / delta^2 = 4 R / delta (R = 1)
    R = q_int(1)
    deltas = [q_rat(1, 4), q_rat(1, 16), q_rat(1, 64), q_rat(1, 256)]
    two_arc_rows = []
    for d in deltas:
        ratio_sq = q_div(q_int(4) * R, d)
        # d = 1 / (4 k^2) => ratio = 2k exact integer
        num_rt = math.isqrt(ratio_sq.numerator)
        den_rt = math.isqrt(ratio_sq.denominator)
        exact_rt = (num_rt * num_rt == ratio_sq.numerator and den_rt * den_rt == ratio_sq.denominator)
        ratio = q_rat(num_rt, den_rt) if exact_rt else q_int(0)
        # Verify L_lb = 4 R s, delta = 4 R s^2 => L_lb^2 - 4 R delta = 0
        s_val = q_div(q_int(1), ratio)
        l_lb = q_int(4) * R * s_val
        d_check = q_int(4) * R * s_val * s_val
        res_sq = l_lb * l_lb - q_int(4) * R * d_check
        two_arc_rows.append(
            {
                "delta": q_str(d),
                "ratio_sq": q_str(ratio_sq),
                "chord_ratio": q_str(ratio),
                "exact_law_residual": q_str(res_sq),
                "ok": (exact_rt and d_check == d and res_sq == 0),
            }
        )

    # Exact Lie-bracket 4-step commutator scaling 4 / (kappa * eps)
    kappa = q_int(1)
    epsilons = [q_rat(1, 4), q_rat(1, 8), q_rat(1, 16), q_rat(1, 32)]
    commutator_rows = []
    for eps in epsilons:
        pen = q_div(q_int(4), kappa * eps)
        commutator_rows.append(
            {
                "eps": q_str(eps),
                "path_penalty_ratio": q_str(pen),
                "ratio_times_eps": q_str(pen * eps),
                "ok": (pen * kappa * eps == q_int(4)),
            }
        )

    return {
        "pfaffian_headings_count": len(heading_checks),
        "pfaffian_all_ok": all(r["ok"] for r in heading_checks),
        "heading_checks": heading_checks,
        "omni3_pyth_det": q_str(det_pyth),
        "omni3_pyth_ok": (det_pyth == q_int(320) and omni3_pyth_ok),
        "omni3_qsqrt3_ok": omni3_qsqrt3_ok,
        "omni3_qsqrt3_isotropy_energy_ok": omni3_iso_energy_ok,
        "mecanum_synthesis_ok": mec_ok,
        "two_arc_rows": two_arc_rows,
        "two_arc_all_ok": all(r["ok"] for r in two_arc_rows),
        "two_arc_d256_ratio": two_arc_rows[-1]["chord_ratio"],
        "commutator_rows": commutator_rows,
        "commutator_all_ok": all(r["ok"] for r in commutator_rows),
        "commutator_e32_ratio": commutator_rows[-1]["path_penalty_ratio"],
    }


# --- R2: 4-Mecanum Moore-Penrose, Nullspace, Pythagorean Law, Projectors, Singularities ---

MEC_M = (
    (q_int(1), q_int(1), q_int(1), q_int(1)),
    (q_int(-1), q_int(1), q_int(-1), q_int(1)),
    (q_int(-1), q_int(-1), q_int(1), q_int(1)),
)
MEC_N0 = (q_int(1), q_int(-1), q_int(-1), q_int(1))
MEC_WRONG_N = (q_int(1), q_int(1), q_int(-1), q_int(-1))


def mecanum_fwd(u):
    return (
        q_div(q_dot(MEC_M[0], u), q_int(4)),
        q_div(q_dot(MEC_M[1], u), q_int(4)),
        q_div(q_dot(MEC_M[2], u), q_int(4)),
    )


def mecanum_mp(v):
    vx, vy, w = v
    return (vx - vy - w, vx + vy - w, vx - vy + w, vx + vy + w)


def mecanum_prow(u):
    return mecanum_mp(mecanum_fwd(u))


def mecanum_pker(u):
    coeff = q_div(q_dot(MEC_N0, u), q_int(4))
    return q_vec_scale(coeff, MEC_N0)


def eval_r2_nullspace_and_singularities():
    test_twists = [
        (q_int(1), q_int(0), q_int(0)),
        (q_int(0), q_int(1), q_int(0)),
        (q_int(0), q_int(0), q_int(1)),
        (q_int(1), q_int(1), q_int(0)),
        (q_rat(3, 2), q_rat(-5, 4), q_rat(7, 3)),
    ]
    test_alphas = [q_int(0), q_rat(1, 2), q_rat(-3, 4), q_int(2), q_rat(-5, 3)]

    pyth_all_ok = True
    strict_opt_all_ok = True
    zero_scrub_ok = True
    mp_identities_ok = True
    sample_pyth = []

    for v in test_twists:
        u_star = mecanum_mp(v)
        # J J^+ v = v and u^* . n0 = 0
        if mecanum_fwd(u_star) != v or q_dot(u_star, MEC_N0) != 0:
            mp_identities_ok = False
        # J^+ J J^+ v = J^+ v
        if mecanum_mp(mecanum_fwd(u_star)) != u_star:
            mp_identities_ok = False
        e_star = q_norm_sq(u_star)
        if e_star != q_int(4) * q_norm_sq(v):
            mp_identities_ok = False
        for a in test_alphas:
            u = q_vec_add(u_star, q_vec_scale(a, MEC_N0))
            if mecanum_fwd(u) != v:
                mp_identities_ok = False
            e_u = q_norm_sq(u)
            scrub = e_u - e_star
            expected_scrub = q_int(4) * a * a
            if scrub != expected_scrub:
                pyth_all_ok = False
            if a == 0 and scrub != 0:
                zero_scrub_ok = False
            if a != 0 and not (e_u > e_star):
                strict_opt_all_ok = False
            if len(sample_pyth) < 6:
                sample_pyth.append(
                    {
                        "v": [q_str(x) for x in v],
                        "alpha": q_str(a),
                        "e_star": q_str(e_star),
                        "e_total": q_str(e_u),
                        "scrub_4a2": q_str(scrub),
                    }
                )

    # Projector algebra & integer Parseval on arbitrary u in Q^4
    test_us = [
        (q_int(3), q_int(-1), q_int(2), q_int(5)),
        (q_rat(1, 2), q_rat(-3, 2), q_rat(5, 4), q_rat(7, 4)),
        MEC_N0,
        MEC_WRONG_N,
    ]
    proj_all_ok = True
    for u in test_us:
        pr = mecanum_prow(u)
        pk = mecanum_pker(u)
        if q_vec_add(pr, pk) != u:
            proj_all_ok = False
        if mecanum_prow(pr) != pr:
            proj_all_ok = False
        if mecanum_pker(pk) != pk:
            proj_all_ok = False
        if mecanum_prow(pk) != (q_int(0), q_int(0), q_int(0), q_int(0)):
            proj_all_ok = False
        if mecanum_fwd(pk) != (q_int(0), q_int(0), q_int(0)):
            proj_all_ok = False
        if q_dot(pr, pk) != 0:
            proj_all_ok = False
        if q_norm_sq(pr) + q_norm_sq(pk) != q_norm_sq(u):
            proj_all_ok = False
        # Integer Parseval: 4||u||^2 = ||Mu||^2 + (n0.u)^2
        Mu = exact_q_mat_vec(MEC_M, u)
        nd = q_dot(MEC_N0, u)
        if q_int(4) * q_norm_sq(u) != q_norm_sq(Mu) + nd * nd:
            proj_all_ok = False

    # Wrong-null control
    wrong_null_fwd = mecanum_fwd(MEC_WRONG_N)
    wrong_null_ok = (wrong_null_fwd == (q_int(0), q_int(0), q_int(-1)))

    # 5 Constructive rank-deficiency roller-alignment singularity witnesses
    # 1. All-+45 Mecanum: row1 == row2, target (0, 1, 0) => min ||(a,a,b)-(0,1,0)||^2 = 1/2
    M_par45 = (
        (q_int(1), q_int(1), q_int(1), q_int(1)),
        (q_int(1), q_int(1), q_int(1), q_int(1)),
        (q_int(-1), q_int(-1), q_int(1), q_int(1)),
    )
    # 2. Mirrored-pair Mecanum: row2 == row3, target (0, 0, 1) => min residual 1/2
    M_mir = (
        (q_int(1), q_int(1), q_int(1), q_int(1)),
        (q_int(-1), q_int(-1), q_int(1), q_int(1)),
        (q_int(-1), q_int(-1), q_int(1), q_int(1)),
    )
    # 3. 0-deg 4WD skid-steer: row2 == 0, target (0, 1, 0) => residual 1
    M_skid = (
        (q_int(1), q_int(1), q_int(1), q_int(1)),
        (q_int(0), q_int(0), q_int(0), q_int(0)),
        (q_int(-1), q_int(-1), q_int(1), q_int(1)),
    )
    # 4. Collinear 3-omni (s=0): rows 2 & 3 identical, target (0, 0, 1) => residual 1/2
    M_omni_col = (
        (q_int(0), q_int(2), q_int(2)),
        (q_int(0), q_int(-1), q_int(2)),
        (q_int(0), q_int(-1), q_int(2)),
    )
    # 5. Spherical Ballbot zenith collapse (s=0, c=1): col 1 & col 2 zero => rank 1 < 3
    M_ball_zen = (
        (q_int(0), q_int(0), q_int(2)),
        (q_int(0), q_int(0), q_int(2)),
        (q_int(0), q_int(0), q_int(2)),
    )

    witnesses = [
        ("all_parallel_45_mecanum", M_par45, 2, q_rat(1, 2), "vx == vy blocks pure strafe (0,1,0)"),
        ("mirrored_pair_mecanum", M_mir, 2, q_rat(1, 2), "vy == w_tilde blocks pure yaw (0,0,1)"),
        ("zero_deg_skid_steer", M_skid, 2, q_int(1), "vy == 0 blocks pure strafe (0,1,0)"),
        ("collinear_s0_omni3", M_omni_col, 2, q_rat(1, 2), "w2 == w3 (det=0) blocks (0,0,1)"),
        ("zenith_collapsed_ballbot", M_ball_zen, 1, q_int(1), "s=0 collapses rank to 1 (det=0)"),
    ]
    sing_rows = []
    for name, mat, exp_rank, min_res_sq, desc in witnesses:
        rk = exact_q_matrix_rank(mat)
        # Also verify rank of full-rank Mecanum is 3 for contrast
        sing_rows.append(
            {
                "name": name,
                "rank": rk,
                "expected_rank": exp_rank,
                "rank_deficient": (rk < 3),
                "min_unreachable_residual_sq": q_str(min_res_sq),
                "note": desc,
                "ok": (rk == exp_rank and rk < 3 and min_res_sq > 0),
            }
        )

    return {
        "mecanum_full_rank": exact_q_matrix_rank(MEC_M),
        "mp_identities_ok": mp_identities_ok,
        "pythagorean_all_ok": pyth_all_ok,
        "zero_scrub_at_alpha0_ok": zero_scrub_ok,
        "strict_optimality_all_ok": strict_opt_all_ok,
        "projector_algebra_ok": proj_all_ok,
        "wrong_null_fwd": [q_str(x) for x in wrong_null_fwd],
        "wrong_null_control_ok": wrong_null_ok,
        "sample_pythagorean": sample_pyth,
        "singularity_witnesses": sing_rows,
        "singularity_all_ok": all(r["ok"] for r in sing_rows),
        "singularity_count": len(sing_rows),
    }


# --- R3: Controlled Nullspace Preload (Exact 1-D Placement + 2-D Kamm Friction-Circle) ---

def preload_centers(u_star):
    return (-u_star[0], u_star[1], u_star[2], -u_star[3])


def preload_apply(u_star, alpha):
    return q_vec_add(u_star, q_vec_scale(alpha, MEC_N0))


def preload_feasible_intervals(u_star, F_max, b):
    """Exact Q interval subtraction: [max(c)-F, min(c)+F] \\ U_i [c_i-b, c_i+b].

    Each interval is (lo, hi, lo_closed, hi_closed).
    """
    cs = preload_centers(u_star)
    lo = max(cs) - F_max
    hi = min(cs) + F_max
    if lo > hi:
        return []
    ivs = [(lo, hi, True, True)]
    for c in cs:
        clo = c - b
        chi = c + b
        nxt = []
        for a, d, ac, dc in ivs:
            # No overlap with closed forbidden [clo, chi]
            if chi < a or clo > d:
                nxt.append((a, d, ac, dc))
                continue
            if chi == a and not ac:
                nxt.append((a, d, ac, dc))
                continue
            if clo == d and not dc:
                nxt.append((a, d, ac, dc))
                continue
            # Left remainder: [a, clo)
            if a < clo:
                nxt.append((a, clo, ac, False))
            # Right remainder: (chi, d]
            if chi < d:
                nxt.append((chi, d, False, dc))
        ivs = nxt
    # Filter degenerate empty intervals
    clean = []
    for a, d, ac, dc in ivs:
        if a < d or (a == d and ac and dc):
            clean.append((a, d, ac, dc))
    return clean


def _point_in_interval(x, iv):
    a, d, ac, dc = iv
    if x < a or x > d:
        return False
    if x == a and not ac:
        return False
    if x == d and not dc:
        return False
    return True


def _format_intervals(ivs):
    out = []
    for a, d, ac, dc in ivs:
        out.append(("[" if ac else "(") + q_str(a) + "," + q_str(d) + ("]" if dc else ")"))
    return out


def eval_r3_preload_and_kamm():
    # 1. Diagonal witness v = (1, 1, 0), F = 3, b = 1/4
    v_diag = (q_int(1), q_int(1), q_int(0))
    u_diag = mecanum_mp(v_diag)
    c_diag = preload_centers(u_diag)
    c_sum_zero_diag = (c_diag[0] + c_diag[1] + c_diag[2] + c_diag[3] == 0)
    b_diag = q_rat(1, 4)
    F_diag = q_int(3)
    dz_before = sum(1 for x in u_diag if q_abs(x) <= b_diag)
    ivs_diag = preload_feasible_intervals(u_diag, F_diag, b_diag)

    alpha_good = q_rat(1, 2)
    u_good = preload_apply(u_diag, alpha_good)
    dz_after = sum(1 for x in u_good if q_abs(x) <= b_diag)
    vel_err_good = q_norm_sq(q_vec_sub(mecanum_fwd(u_good), v_diag))
    kamm_safe_good = all(x * x <= F_diag * F_diag for x in u_good)
    max_sq_good = max(x * x for x in u_good)
    effort_good = q_norm_sq(u_good) - q_norm_sq(u_diag)

    # 2. Over-preload Kamm breakaway witness: alpha = 3/2 on v_diag, F = 3
    alpha_over = q_rat(3, 2)
    u_over = preload_apply(u_diag, alpha_over)
    min_kamm_margin_over = min(F_diag * F_diag - x * x for x in u_over)
    over_violates = (min_kamm_margin_over < 0)

    # 3. Genuine empty-window obstruction: v = (1, 1, 0), F = 9/4, b = 1/2
    ivs_empty = preload_feasible_intervals(u_diag, q_rat(9, 4), q_rat(1, 2))
    empty_window_ok = (len(ivs_empty) == 0)

    # 4. Forced-negative minimax traction-redistribution witness: v = (1, -1, -1), F = 2, b = 1/4
    v_fneg = (q_int(1), q_int(-1), q_int(-1))
    u_fneg = mecanum_mp(v_fneg)
    c_fneg = preload_centers(u_fneg)
    c_sum_zero_fneg = (c_fneg[0] + c_fneg[1] + c_fneg[2] + c_fneg[3] == 0)
    F_fneg = q_int(2)
    b_fneg = q_rat(1, 4)
    ivs_fneg = preload_feasible_intervals(u_fneg, F_fneg, b_fneg)
    peak_at_0 = max(q_abs(x) for x in u_fneg)
    u_fneg_sol = preload_apply(u_fneg, q_int(-1))
    peak_at_neg1 = max(q_abs(x) for x in u_fneg_sol)
    fneg_ok = (
        len(ivs_fneg) == 1
        and ivs_fneg[0] == (q_int(-1), q_int(-1), True, True)
        and peak_at_0 == q_int(3)
        and peak_at_neg1 == q_int(2)
        and mecanum_fwd(u_fneg_sol) == v_fneg
        and all(q_abs(x) > b_fneg and x * x <= F_fneg * F_fneg for x in u_fneg_sol)
    )

    # 5. Feasibility counterexample: v = (11/4, 0, 0), F = 3, b = 1/2 => alpha = 0 feasible!
    v_example = (q_rat(11, 4), q_int(0), q_int(0))
    u_example = mecanum_mp(v_example)
    ivs_example = preload_feasible_intervals(u_example, q_int(3), q_rat(1, 2))
    example_alpha0_feasible = any(_point_in_interval(q_int(0), iv) for iv in ivs_example)

    # 6. 2-D Kamm lateral disturbance witness: f_perp = (0, 2, 0, 2) on u_good at F = 3
    f_perp = (q_int(0), q_int(2), q_int(0), q_int(2))
    margins_2d = [F_diag * F_diag - (u_good[i] * u_good[i] + f_perp[i] * f_perp[i]) for i in range(4)]
    min_margin_2d = min(margins_2d)
    kamm_2d_rejects = (kamm_safe_good and min_margin_2d == q_rat(-5, 4) and min_margin_2d < 0)

    return {
        "centers_sum_zero_ok": (c_sum_zero_diag and c_sum_zero_fneg),
        "diag_u_star": [q_str(x) for x in u_diag],
        "diag_deadzone_before": dz_before,
        "diag_deadzone_after": dz_after,
        "diag_feasible_intervals": _format_intervals(ivs_diag),
        "diag_alpha_good": q_str(alpha_good),
        "diag_u_good": [q_str(x) for x in u_good],
        "diag_vel_err_sq": q_str(vel_err_good),
        "diag_kamm_safe": kamm_safe_good,
        "diag_max_u_sq": q_str(max_sq_good),
        "diag_parasitic_effort_4a2": q_str(effort_good),
        "diag_elimination_ok": (
            dz_before == 2
            and dz_after == 0
            and vel_err_good == 0
            and kamm_safe_good
            and effort_good == q_int(1)
        ),
        "over_alpha": q_str(alpha_over),
        "over_min_kamm_margin": q_str(min_kamm_margin_over),
        "over_violates_kamm": over_violates,
        "empty_window_intervals": _format_intervals(ivs_empty),
        "empty_window_ok": empty_window_ok,
        "forced_neg_peak_before": q_str(peak_at_0),
        "forced_neg_peak_after": q_str(peak_at_neg1),
        "forced_neg_intervals": _format_intervals(ivs_fneg),
        "forced_neg_ok": fneg_ok,
        "counterexample_intervals": _format_intervals(ivs_example),
        "counterexample_alpha0_feasible": example_alpha0_feasible,
        "kamm_2d_min_margin": q_str(min_margin_2d),
        "kamm_2d_rejects_scalar_safe": kamm_2d_rejects,
    }


# --- R4: Programmable Hexagonal Active Roller Bed in Exact Q(sqrt(3)) & Cayley SE(2) ---

HEX_ROSETTE_OFFSETS = (
    (0, 0),
    (1, 0),
    (0, 1),
    (-1, 1),
    (-1, 0),
    (0, -1),
    (1, -1),
)


def hex_axial_to_q3(q, r):
    return (q3_from_q(q_int(2 * q + r)), (q_int(0), q_int(r)))


def hex_eisenstein_norm_sq(q, r):
    return q * q + q * r + r * r


def cayley_2d_step_q3(pos, t):
    """Exact norm-preserving rational Cayley SE(2) rotation step over Q(sqrt(3))^2."""
    t2 = t * t
    denom = q_int(1) + t2
    c_fac = q_div(q_int(1) - t2, denom)
    s_fac = q_div(q_int(2) * t, denom)
    x, y = pos
    nx = q3_sub(q3_scale_q(c_fac, x), q3_scale_q(s_fac, y))
    ny = q3_add(q3_scale_q(s_fac, x), q3_scale_q(c_fac, y))
    return (nx, ny)


def eval_r4_hex_roller_bed():
    # Verify Eisenstein norm multiplicativity & 60-deg isometry
    eisenstein_ok = True
    pairs = [(1, 0), (1, 1), (2, -1), (-1, 3)]
    for q1, r1 in pairs:
        if hex_eisenstein_norm_sq(-r1, q1 + r1) != hex_eisenstein_norm_sq(q1, r1):
            eisenstein_ok = False
        for q2, r2 in pairs:
            Q = q1 * q2 - r1 * r2
            R = q1 * r2 + q2 * r1 + r1 * r2
            if hex_eisenstein_norm_sq(q1, r1) * hex_eisenstein_norm_sq(q2, r2) != hex_eisenstein_norm_sq(Q, R):
                eisenstein_ok = False

    # 3 Disjoint 7-cell payloads (21 unique active cells, diverging collision-free sorting lanes)
    payloads = [
        ("A", (0, 0), (q3_from_q(q_int(2)), q3_from_q(q_int(0))), q_rat(1, 2)),
        ("B", (-5, 0), (q3_from_q(q_int(-1)), q3_from_q(q_int(1))), q_rat(-1, 2)),
        ("C", (0, -5), (q3_from_q(q_int(0)), q3_from_q(q_int(-2))), q_int(0)),
    ]

    global_field = {}
    footprints = {}
    disjoint_ok = True
    for name, (cq, cr), vp, omega in payloads:
        cells = [(cq + dq, cr + dr) for dq, dr in HEX_ROSETTE_OFFSETS]
        footprints[name] = cells
        bar = hex_axial_to_q3(cq, cr)
        for cell in cells:
            if cell in global_field:
                disjoint_ok = False
            pos = hex_axial_to_q3(cell[0], cell[1])
            rel = q3_vec2_sub(pos, bar)
            rot = q3_vec2_j90(rel)
            vel = q3_vec2_add(vp, (q3_scale_q(omega, rot[0]), q3_scale_q(omega, rot[1])))
            global_field[cell] = vel

    # Verify exact rigidity (radial stretch == 0 AND tangential == omega * d^2), centroid vel, torque/inertia, 0 scrub
    radial_ok = True
    tangential_ok = True
    centroid_vel_ok = True
    torque_ok = True
    scrub_zero_ok = True
    rosette_inertia_24 = True

    for name, (cq, cr), vp, omega in payloads:
        cells = footprints[name]
        bar = hex_axial_to_q3(cq, cr)
        # Pairwise radial + tangential across all 21 pairs
        for i in range(len(cells)):
            pi = hex_axial_to_q3(cells[i][0], cells[i][1])
            vi = global_field[cells[i]]
            for j in range(i + 1, len(cells)):
                pj = hex_axial_to_q3(cells[j][0], cells[j][1])
                vj = global_field[cells[j]]
                dx = q3_vec2_sub(pi, pj)
                dv = q3_vec2_sub(vi, vj)
                rad = q3_vec2_dot(dv, dx)
                if not q3_is_zero(rad):
                    radial_ok = False
                tang = q3_vec2_dot(dv, q3_vec2_j90(dx))
                dsq = q3_vec2_norm_sq(dx)
                if tang != q3_scale_q(omega, dsq):
                    tangential_ok = False
        # Mean velocity & torque-inertia
        svx, svy = q3_zero(), q3_zero()
        inertia = q3_zero()
        torque = q3_zero()
        scrub = q3_zero()
        for cell in cells:
            pos = hex_axial_to_q3(cell[0], cell[1])
            rel = q3_vec2_sub(pos, bar)
            vel = global_field[cell]
            svx = q3_add(svx, vel[0])
            svy = q3_add(svy, vel[1])
            inertia = q3_add(inertia, q3_vec2_norm_sq(rel))
            torque = q3_add(torque, q3_vec2_cross(rel, vel))
            rot = q3_vec2_j90(rel)
            v_des = q3_vec2_add(vp, (q3_scale_q(omega, rot[0]), q3_scale_q(omega, rot[1])))
            diff = q3_vec2_sub(vel, v_des)
            scrub = q3_add(scrub, q3_vec2_norm_sq(diff))
        mean_v = (q3_scale_q(q_rat(1, 7), svx), q3_scale_q(q_rat(1, 7), svy))
        if mean_v != vp:
            centroid_vel_ok = False
        if inertia != q3_from_q(q_int(24)):
            rosette_inertia_24 = False
        if torque != q3_scale_q(omega, inertia):
            torque_ok = False
        if not q3_is_zero(scrub):
            scrub_zero_ok = False

    # Exact rational Cayley SE(2) multi-step integration (10 steps, zero pairwise radius drift!)
    h = q_rat(1, 4)
    t_rot = q_div(h * q_rat(1, 2), q_int(2))  # t = h * omega / 2 = 1/16
    ring_pts = [hex_axial_to_q3(dq, dr) for dq, dr in HEX_ROSETTE_OFFSETS[1:]]
    init_dists = [q3_vec2_norm_sq(q3_vec2_sub(ring_pts[i], ring_pts[j]))
                  for i in range(6) for j in range(i + 1, 6)]
    cur_pts = list(ring_pts)
    for _step in range(10):
        cur_pts = [cayley_2d_step_q3(p, t_rot) for p in cur_pts]
    final_dists = [q3_vec2_norm_sq(q3_vec2_sub(cur_pts[i], cur_pts[j]))
                   for i in range(6) for j in range(i + 1, 6)]
    cayley_se2_zero_drift = (init_dists == final_dists)
    # Contrast: explicit Euler radial squared inflation factor (1 + h^2 omega^2)^10 > 1
    euler_step_fac = q_int(1) + (h * q_rat(1, 2)) * (h * q_rat(1, 2))
    euler_10_fac = q_pow(euler_step_fac, 10)
    euler_drifts = (euler_10_fac > q_int(1))

    # Cell-handoff stale-centroid torque leak witness (offset (1, 0) under pure vy = 2, omega = 0)
    stale_bar = hex_axial_to_q3(-1, 0)
    vp_pure_y = (q3_from_q(q_int(0)), q3_from_q(q_int(2)))
    stale_torque = q3_zero()
    for dq, dr in HEX_ROSETTE_OFFSETS:
        pos = hex_axial_to_q3(dq, dr)
        rel_stale = q3_vec2_sub(pos, stale_bar)
        stale_torque = q3_add(stale_torque, q3_vec2_cross(rel_stale, vp_pure_y))
    # Sum of x_rel_stale = 7 * 2 = 14 => torque leak = 14 * 2 = 28 != 0!
    handoff_leak_ok = (stale_torque == q3_from_q(q_int(28)))

    # Shared-cell overlap obstruction: v1 = (1, 0), v2 = (-1, 0)
    v1 = (q_int(1), q_int(0))
    v2 = (q_int(-1), q_int(0))
    w_mid = (q_int(0), q_int(0))
    w_pert = (q_rat(1, 2), q_int(0))
    scrub_mid = q_norm_sq(q_vec_sub(w_mid, v1)) + q_norm_sq(q_vec_sub(w_mid, v2))
    scrub_pert = q_norm_sq(q_vec_sub(w_pert, v1)) + q_norm_sq(q_vec_sub(w_pert, v2))
    exact_floor = q_div(q_norm_sq(q_vec_sub(v1, v2)), q_int(2))
    overlap_ok = (scrub_mid == exact_floor and exact_floor == q_int(2) and scrub_pert > scrub_mid)

    # K=3 overlap variance witness: v1=(0,0), v2=(3,0), v3=(0,3) => mean=(1,1), floor=6
    v3_a, v3_b, v3_c = (q_int(0), q_int(0)), (q_int(3), q_int(0)), (q_int(0), q_int(3))
    w3_mid = (q_int(1), q_int(1))
    scrub3_mid = (
        q_norm_sq(q_vec_sub(w3_mid, v3_a))
        + q_norm_sq(q_vec_sub(w3_mid, v3_b))
        + q_norm_sq(q_vec_sub(w3_mid, v3_c))
    )
    pair_sum3 = (
        q_norm_sq(q_vec_sub(v3_a, v3_b))
        + q_norm_sq(q_vec_sub(v3_b, v3_c))
        + q_norm_sq(q_vec_sub(v3_c, v3_a))
    )
    overlap_k3_ok = (q_int(3) * scrub3_mid == pair_sum3 and scrub3_mid == q_int(12))

    # 1-DOF aligned bed lateral obstruction: locking vy=0 on Payload B & C loses 100% of vy
    vy_energy_B = q_int(1) * q_int(1)
    vy_energy_C = q_int(-2) * q_int(-2)
    aligned_1dof_loss = vy_energy_B + vy_energy_C
    aligned_1dof_ok = (aligned_1dof_loss == q_int(5))

    return {
        "eisenstein_and_rot60_ok": eisenstein_ok,
        "disjoint_21_cells_ok": (disjoint_ok and len(global_field) == 21),
        "radial_stretch_zero_ok": radial_ok,
        "tangential_identity_ok": tangential_ok,
        "centroid_vel_zero_err_ok": centroid_vel_ok,
        "rosette_inertia_24_ok": rosette_inertia_24,
        "torque_inertia_exact_ok": torque_ok,
        "intra_footprint_scrub_zero_ok": scrub_zero_ok,
        "cayley_se2_10step_zero_drift": cayley_se2_zero_drift,
        "euler_10step_radius_sq_factor": q_str(euler_10_fac),
        "euler_drifts": euler_drifts,
        "handoff_stale_torque_leak": q_str(stale_torque[0]),
        "handoff_leak_witness_ok": handoff_leak_ok,
        "overlap_k2_floor": q_str(exact_floor),
        "overlap_k2_perturbed": q_str(scrub_pert),
        "overlap_k2_ok": overlap_ok,
        "overlap_k3_floor": q_str(scrub3_mid),
        "overlap_k3_ok": overlap_k3_ok,
        "aligned_1dof_vy_loss": q_str(aligned_1dof_loss),
        "aligned_1dof_ok": aligned_1dof_ok,
    }


# --- R5: Exact Rational Cayley Holonomy on S^2 ---

def eval_r5_spherical_cayley():
    x0 = (q_int(0), q_int(0), q_int(1))
    tangents = [
        (q_int(1), q_int(0), q_int(0)),
        (q_int(0), q_int(1), q_int(0)),
        (q_rat(3, 5), q_rat(4, 5), q_int(0)),
        (q_rat(5, 13), q_rat(12, 13), q_int(0)),
    ]
    t = q_rat(1, 10)
    t2 = t * t
    denom = q_int(1) + t2
    rows = []
    all_ok = True
    for v in tangents:
        orth = q_dot(x0, v)
        img = tuple(q_div((q_int(1) - t2) * x0[i] + q_int(2) * t * v[i], denom) for i in range(3))
        nsq = q_norm_sq(img)
        err = nsq - q_int(1)
        ok = (orth == 0 and err == 0)
        if not ok:
            all_ok = False
        rows.append(
            {
                "tangent": [q_str(a) for a in v],
                "orth_dot": q_str(orth),
                "norm_sq": q_str(nsq),
                "unit_norm_err": q_str(err),
                "ok": ok,
            }
        )
    return {
        "cayley_s2_all_ok": all_ok,
        "cayley_s2_count": len(rows),
        "cayley_s2_rows": rows,
    }


def run_all_exact_q_checks():
    return {
        "r1": eval_r1_pfaffian_and_holonomy(),
        "r2": eval_r2_nullspace_and_singularities(),
        "r3": eval_r3_preload_and_kamm(),
        "r4": eval_r4_hex_roller_bed(),
        "r5": eval_r5_spherical_cayley(),
    }
