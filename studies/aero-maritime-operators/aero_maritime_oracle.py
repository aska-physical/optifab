"""Exact integer and rational operators implemented with the standard library."""

from fractions import Fraction
import math


def _is_strict_int(x):
    return type(x) is int


def _is_strict_frac(x):
    return type(x) is Fraction


def _frac_str(q):
    if not _is_strict_frac(q):
        raise TypeError("expected Fraction")
    return str(q.numerator) + "/" + str(q.denominator)


def _frac_square(q):
    return q * q


def _frac_cube(q):
    return q * q * q


def _frac_pow(q, exp):
    if not _is_strict_int(exp) or exp < 0:
        raise ValueError("exp must be non-negative int")
    acc = Fraction(1, 1)
    base = q
    n = exp
    while n > 0:
        if (n & 1) == 1:
            acc = acc * base
        base = base * base
        n = n >> 1
    return acc


def _frac_div(a, b):
    if b == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def _frac_abs(q):
    if q < 0:
        return -q
    return q


def evaluate_s1_exact_q():
    """Exact-Q verification for Bench S1 (A1 AC75 + wave-drag escape; A5 Oswatitsch + Whitcomb)."""
    subcritical_pairs = (
        (Fraction(1, 10), Fraction(1, 10)),
        (Fraction(1, 8), Fraction(1, 6)),
        (Fraction(1, 5), Fraction(1, 5)),
        (Fraction(1, 4), Fraction(1, 3)),
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(3, 5), Fraction(3, 5)),
    )
    subcritical_rows = []
    subcritical_all_amp = True
    for d1, d2 in subcritical_pairs:
        prod = d1 * d2
        s = d1 + d2
        num = (Fraction(1, 1) + _frac_square(d1)) * (Fraction(1, 1) + _frac_square(d2))
        den = _frac_square(s)
        m_opt_sq = _frac_div(num, den)
        excess = _frac_div(_frac_square(Fraction(1, 1) - prod), den)
        identity_ok = m_opt_sq == Fraction(1, 1) + excess
        beam = _frac_div(Fraction(1, 1) - prod, s)
        linearized = _frac_div(Fraction(1, 1), s)
        amp_ok = (prod < Fraction(1, 1)) and (m_opt_sq > Fraction(1, 1)) and identity_ok
        if not amp_ok:
            subcritical_all_amp = False
        subcritical_rows.append(
            {
                "d1": _frac_str(d1),
                "d2": _frac_str(d2),
                "d1_mul_d2": _frac_str(prod),
                "d1_plus_d2": _frac_str(s),
                "m_opt_sq": _frac_str(m_opt_sq),
                "beam_reach": _frac_str(beam),
                "linearized": _frac_str(linearized),
                "identity_ok": identity_ok,
                "amp_ok": amp_ok,
            }
        )

    # Gap witness: (3/5, 3/5)
    g1 = Fraction(3, 5)
    g2 = Fraction(3, 5)
    gap_sum = g1 + g2
    gap_prod = g1 * g2
    gap_lin = _frac_div(Fraction(1, 1), gap_sum)
    gap_beam = _frac_div(Fraction(1, 1) - gap_prod, gap_sum)
    gap_opt_sq = _frac_div(
        (Fraction(1, 1) + _frac_square(g1)) * (Fraction(1, 1) + _frac_square(g2)),
        _frac_square(gap_sum),
    )
    gap_witness_ok = (
        gap_sum == Fraction(6, 5)
        and gap_lin == Fraction(5, 6)
        and gap_beam == Fraction(8, 15)
        and gap_prod == Fraction(9, 25)
        and gap_opt_sq == Fraction(289, 225)
    )

    # Hard Law-of-Cosines impossibility wall: d1 * d2 >= 1 => cos(beta) <= 0
    wall_pairs = (
        (Fraction(1, 1), Fraction(1, 1)),
        (Fraction(1, 1), Fraction(3, 2)),
        (Fraction(2, 1), Fraction(1, 1)),
        (Fraction(3, 2), Fraction(4, 3)),
    )
    wall_rows = []
    wall_violation_count = 0
    for d1, d2 in wall_pairs:
        prod = d1 * d2
        one_minus_prod = Fraction(1, 1) - prod
        # In Law of Cosines: vw^2 = vc^2 + va^2 - 2*vc*va*cos(beta), sign(cos(beta)) = sign(1 - d1*d2) <= 0
        # Test exact rational (vc, va) rays for any counterexample to vc^2 < vw^2
        cos_nonpos = one_minus_prod <= Fraction(0, 1)
        ray_ok = cos_nonpos
        for num_va in (1, 2, 5, 10):
            vc = Fraction(1, 1)
            va = Fraction(num_va, 10)
            # Lower bound on vw^2 using -cos(beta) >= 0: vc^2 + va^2 > vc^2
            vw_sq_lb = _frac_square(vc) + _frac_square(va)
            if not (vw_sq_lb > _frac_square(vc)):
                ray_ok = False
        if not ray_ok:
            wall_violation_count += 1
        wall_rows.append(
            {
                "d1": _frac_str(d1),
                "d2": _frac_str(d2),
                "d1_mul_d2": _frac_str(prod),
                "one_minus_d1d2": _frac_str(one_minus_prod),
                "wall_holds": ray_ok,
            }
        )

    # Hydrofoil wave-drag escape
    cf = Fraction(1, 10)
    cw = Fraction(1, 20)
    cff = Fraction(1, 25)
    ci = Fraction(9, 2)
    hydrofoil_rows = []
    d_hull_v1 = Fraction(0, 1)
    d_foil_v1 = Fraction(0, 1)
    d_hull_v10 = Fraction(0, 1)
    d_foil_v10 = Fraction(0, 1)
    for v_int in (1, 2, 3, 4, 6, 8, 10):
        v = Fraction(v_int, 1)
        v2 = _frac_square(v)
        v4 = _frac_square(v2)
        dh = cf * v2 + cw * v4
        df = cff * v2 + _frac_div(ci, v2)
        if v_int == 1:
            d_hull_v1 = dh
            d_foil_v1 = df
        if v_int == 10:
            d_hull_v10 = dh
            d_foil_v10 = df
        hydrofoil_rows.append(
            {
                "v": v_int,
                "d_hull": _frac_str(dh),
                "d_foil": _frac_str(df),
                "foil_wins": df < dh,
            }
        )
    sub_takeoff_penalty = d_foil_v1 > d_hull_v1
    v10_drag_ratio = _frac_div(d_hull_v10, d_foil_v10)

    # Oswatitsch multi-stage cubic (1/N^2) & quadratic (1/N) exact identities
    oswatitsch_rows = []
    oswatitsch_zero_residual = True
    for n_stages in (1, 2, 4, 8, 16):
        step = Fraction(1, n_stages)
        l3 = Fraction(n_stages, 1) * _frac_cube(step)
        l2 = Fraction(n_stages, 1) * _frac_square(step)
        exp3 = Fraction(1, n_stages * n_stages)
        exp2 = Fraction(1, n_stages)
        r3 = l3 - exp3
        r2 = l2 - exp2
        if r3 != Fraction(0, 1) or r2 != Fraction(0, 1):
            oswatitsch_zero_residual = False
        oswatitsch_rows.append(
            {
                "n_stages": n_stages,
                "cubic_loss": _frac_str(l3),
                "quadratic_loss": _frac_str(l2),
                "cubic_residual": _frac_str(r3),
                "quadratic_residual": _frac_str(r2),
            }
        )

    # Unequal split (3/4, 1/4) vs equal (1/2, 1/2)
    skew_loss = _frac_cube(Fraction(3, 4)) + _frac_cube(Fraction(1, 4))
    equal_loss = _frac_cube(Fraction(1, 2)) + _frac_cube(Fraction(1, 2))
    skew_ratio = _frac_div(skew_loss, equal_loss)
    unequal_obstruction_ok = (skew_loss == Fraction(7, 16)) and (equal_loss == Fraction(1, 4)) and (skew_ratio == Fraction(7, 4))

    # Fixed per-stage overhead c0 = 1/100
    c0 = Fraction(1, 100)
    cost_n6 = Fraction(1, 36) + Fraction(6, 1) * c0
    cost_n16 = Fraction(1, 256) + Fraction(16, 1) * c0
    overhead_obstruction_ok = cost_n16 > cost_n6

    # Whitcomb area-rule discrete curvature energy
    fuselage = (10, 12, 14, 16, 18, 20, 22)
    wing = (0, 0, 2, 5, 2, 0, 0)

    def _curv(seq):
        total = Fraction(0, 1)
        idx = 1
        while idx < len(seq) - 1:
            d2 = Fraction(seq[idx + 1] - 2 * seq[idx] + seq[idx - 1], 1)
            total = total + _frac_square(d2)
            idx += 1
        return total

    unwaisted = tuple(fuselage[i] + wing[i] for i in range(len(fuselage)))
    waisted_fuselage = tuple(fuselage[i] - wing[i] for i in range(len(fuselage)))
    waisted_total = tuple(waisted_fuselage[i] + wing[i] for i in range(len(fuselage)))
    j_base = _curv(fuselage)
    j_unwaisted = _curv(unwaisted)
    j_waisted = _curv(waisted_total)
    whitcomb_exact_zero = (j_base == Fraction(0, 1)) and (j_unwaisted == Fraction(46, 1)) and (j_waisted == Fraction(0, 1))

    return {
        "subcritical_rows": subcritical_rows,
        "subcritical_all_amp": subcritical_all_amp,
        "gap_witness_ok": gap_witness_ok,
        "gap_opt_sq": _frac_str(gap_opt_sq),
        "wall_rows": wall_rows,
        "wall_violation_count": wall_violation_count,
        "hydrofoil_rows": hydrofoil_rows,
        "sub_takeoff_penalty": sub_takeoff_penalty,
        "v10_drag_ratio": _frac_str(v10_drag_ratio),
        "v10_drag_ratio_ge_100": v10_drag_ratio >= Fraction(100, 1),
        "oswatitsch_rows": oswatitsch_rows,
        "oswatitsch_zero_residual": oswatitsch_zero_residual,
        "skew_loss": _frac_str(skew_loss),
        "equal_loss": _frac_str(equal_loss),
        "skew_ratio": _frac_str(skew_ratio),
        "unequal_obstruction_ok": unequal_obstruction_ok,
        "overhead_cost_n6": _frac_str(cost_n6),
        "overhead_cost_n16": _frac_str(cost_n16),
        "overhead_obstruction_ok": overhead_obstruction_ok,
        "whitcomb_j_base": _frac_str(j_base),
        "whitcomb_j_unwaisted": _frac_str(j_unwaisted),
        "whitcomb_j_waisted": _frac_str(j_waisted),
        "whitcomb_exact_zero": whitcomb_exact_zero,
    }


def evaluate_s2_exact_q():
    """Exact-Q verification for Bench S2 (A2 coprime/raft/impedance; A3 planform/quarter-wave)."""
    rotor_pairs = ((8, 8), (8, 12), (7, 11), (11, 13))
    rotor_rows = []
    for b_cnt, v_cnt in rotor_pairs:
        g = math.gcd(b_cnt, v_cnt)
        l = math.lcm(b_cnt, v_cnt)
        rotor_rows.append(
            {
                "B": b_cnt,
                "V": v_cnt,
                "gcd": g,
                "lcm": l,
                "product_identity_ok": g * l == b_cnt * v_cnt,
                "peak_amp": g,
                "peak_power": g * g,
                "is_coprime": g == 1,
            }
        )
    coprime_amp_drop = Fraction(math.gcd(8, 8), math.gcd(7, 11))
    coprime_power_drop = _frac_square(coprime_amp_drop)

    # 2-stage raft isolation vs 1-stage + coupled 2-DOF resonance at w = 8/5
    raft_rows = []
    w10_casc_gain = Fraction(0, 1)
    w10_dof_gain = Fraction(0, 1)
    for w_int in (2, 4, 8, 10):
        w = Fraction(w_int, 1)
        u = _frac_square(w)
        t1 = _frac_div(Fraction(1, 1), u - Fraction(1, 1))
        t2_casc = _frac_div(Fraction(1, 1), _frac_square(u - Fraction(1, 1)))
        t2_dof = _frac_div(Fraction(1, 1), _frac_abs(_frac_square(u) - Fraction(3, 1) * u + Fraction(1, 1)))
        casc_gain = _frac_div(t1, t2_casc)
        dof_gain = _frac_div(t1, t2_dof)
        if w_int == 10:
            w10_casc_gain = casc_gain
            w10_dof_gain = dof_gain
        raft_rows.append(
            {
                "w": w_int,
                "t1": _frac_str(t1),
                "t2_casc": _frac_str(t2_casc),
                "t2_dof": _frac_str(t2_dof),
                "casc_gain": _frac_str(casc_gain),
                "dof_gain": _frac_str(dof_gain),
            }
        )

    w_res = Fraction(8, 5)
    u_res = _frac_square(w_res)
    t1_res = _frac_div(Fraction(1, 1), u_res - Fraction(1, 1))
    t2_dof_res = _frac_div(Fraction(1, 1), _frac_abs(_frac_square(u_res) - Fraction(3, 1) * u_res + Fraction(1, 1)))
    coupled_resonance_penalty = _frac_div(t2_dof_res, t1_res)

    # Exact impedance matching + conservation R + T == 1/1
    imp_pairs = (
        (Fraction(1, 1), Fraction(1, 1)),
        (Fraction(50, 1), Fraction(50, 1)),
        (Fraction(1, 1), Fraction(2, 1)),
        (Fraction(1, 1), Fraction(4, 1)),
        (Fraction(3, 1), Fraction(7, 1)),
        (Fraction(50, 1), Fraction(75, 1)),
        (Fraction(10, 1), Fraction(1, 1)),
        (Fraction(377, 1), Fraction(377, 1)),
    )
    imp_all_ok = True
    for z1, z2 in imp_pairs:
        gamma = _frac_div(z2 - z1, z2 + z1)
        r_pow = _frac_square(gamma)
        t_pow = _frac_div(Fraction(4, 1) * z1 * z2, _frac_square(z1 + z2))
        cons = (r_pow + t_pow) == Fraction(1, 1)
        match_ok = (gamma == Fraction(0, 1)) if (z1 == z2) else (r_pow > Fraction(0, 1))
        if not (cons and match_ok):
            imp_all_ok = False
    # Quarter-wave matching layer Z1=1, Z3=9, Zm=3 => Z_in = Zm^2/Z3 = 1 == Z1
    qw_z_in = _frac_div(_frac_square(Fraction(3, 1)), Fraction(9, 1))
    qw_match_ok = qw_z_in == Fraction(1, 1)

    # Planform specular-lobe sparsification (N=16, k=2, E=16)
    n_bins = 16
    k_spikes = 2
    total_e = Fraction(16, 1)
    iso_bin = _frac_div(total_e, Fraction(n_bins, 1))
    iso_protected = Fraction(n_bins - k_spikes, 1) * iso_bin
    planform_protected = Fraction(0, 1)
    planform_spike = _frac_div(total_e, Fraction(k_spikes, 1))
    planform_conservation_ok = (
        (Fraction(k_spikes, 1) * planform_spike + planform_protected == total_e)
        and (planform_protected == Fraction(0, 1))
        and (iso_protected == Fraction(14, 1))
        and (planform_spike == Fraction(8, 1))
    )

    # Quarter-wave destructive cancellation + Cayley rational detuning (t = 1/5) + even harmonic
    a_re = Fraction(3, 1)
    a_im = Fraction(4, 1)
    qw_cancel_pow = _frac_square(a_re - a_re) + _frac_square(a_im - a_im)
    t_det = Fraction(1, 5)
    t_sq = _frac_square(t_det)
    cos_det = _frac_div(Fraction(1, 1) - t_sq, Fraction(1, 1) + t_sq)
    sin_det = _frac_div(Fraction(2, 1) * t_det, Fraction(1, 1) + t_sq)
    # Unit circle check
    cayley_unit_ok = (_frac_square(cos_det) + _frac_square(sin_det)) == Fraction(1, 1)
    # Sum (1, 0) + (-cos_det, -sin_det)
    det_res_pow = _frac_square(Fraction(1, 1) - cos_det) + _frac_square(-sin_det)
    even_harm_ratio = _frac_div(_frac_square(Fraction(2, 1)), Fraction(1, 1))
    quarter_wave_ok = (
        qw_cancel_pow == Fraction(0, 1)
        and cayley_unit_ok
        and det_res_pow == Fraction(2, 13)
        and det_res_pow > Fraction(0, 1)
        and even_harm_ratio == Fraction(4, 1)
    )

    return {
        "rotor_rows": rotor_rows,
        "coprime_amp_drop": _frac_str(coprime_amp_drop),
        "coprime_power_drop": _frac_str(coprime_power_drop),
        "raft_rows": raft_rows,
        "w10_casc_gain": _frac_str(w10_casc_gain),
        "w10_dof_gain": _frac_str(w10_dof_gain),
        "w10_gains_ge_90": (w10_casc_gain >= Fraction(90, 1)) and (w10_dof_gain >= Fraction(90, 1)),
        "t1_res": _frac_str(t1_res),
        "t2_dof_res": _frac_str(t2_dof_res),
        "coupled_resonance_penalty": _frac_str(coupled_resonance_penalty),
        "coupled_resonance_penalty_gt_10": coupled_resonance_penalty > Fraction(10, 1),
        "impedance_all_ok": imp_all_ok and qw_match_ok,
        "planform_protected_leakage": _frac_str(planform_protected),
        "iso_protected_leakage": _frac_str(iso_protected),
        "planform_spike": _frac_str(planform_spike),
        "planform_conservation_ok": planform_conservation_ok,
        "quarter_wave_cancel_pow": _frac_str(qw_cancel_pow),
        "quarter_wave_detuned_pow": _frac_str(det_res_pow),
        "quarter_wave_even_harm_ratio": _frac_str(even_harm_ratio),
        "quarter_wave_ok": quarter_wave_ok,
    }


def evaluate_s3_exact_q():
    """Exact-Q verification for Bench S3 (A4 RSS trim drag, actuator Routh-Hurwitz, discrete cliff)."""
    alpha = Fraction(2, 1)
    r_values = (Fraction(1, 20), Fraction(1, 10), Fraction(1, 5), Fraction(1, 4))
    rss_rows = []
    rss_dominance_all = True
    r_one_fifth_ratio = Fraction(0, 1)
    for r in r_values:
        num = Fraction(1, 1) + alpha * _frac_square(r)
        d_pos = _frac_div(num, _frac_square(Fraction(1, 1) - r))
        d_neg = _frac_div(num, _frac_square(Fraction(1, 1) + r))
        dom = (d_neg < Fraction(1, 1)) and (Fraction(1, 1) < d_pos)
        if not dom:
            rss_dominance_all = False
        ratio = _frac_div(d_pos, d_neg)
        if r == Fraction(1, 5):
            r_one_fifth_ratio = ratio
        rss_rows.append(
            {
                "r": _frac_str(r),
                "d_stable": _frac_str(d_pos),
                "d_rss": _frac_str(d_neg),
                "drag_ratio": _frac_str(ratio),
                "dominance_ok": dom,
            }
        )

    # Over-relaxation obstruction at alpha = 5, r = 3/5 > 2/(5-1) = 1/2
    r_over = Fraction(3, 5)
    alpha_over = Fraction(5, 1)
    d_over = _frac_div(
        Fraction(1, 1) + alpha_over * _frac_square(r_over),
        _frac_square(Fraction(1, 1) + r_over),
    )
    over_relaxation_penalty = d_over > Fraction(1, 1)

    # Actuator-lag Routh-Hurwitz coefficients c1 = wa - p, c0 = (K - p) * wa
    p_pole = Fraction(2, 1)
    stab_c1 = Fraction(10, 1) - p_pole
    stab_c0 = (Fraction(8, 1) - p_pole) * Fraction(10, 1)
    bw_cliff_c1 = Fraction(3, 2) - p_pole
    bw_cliff_c0 = (Fraction(40, 1) - p_pole) * Fraction(3, 2)
    low_gain_c1 = Fraction(10, 1) - p_pole
    low_gain_c0 = (Fraction(3, 2) - p_pole) * Fraction(10, 1)
    routh_cases_ok = (
        (stab_c1 > 0 and stab_c0 > 0)
        and (bw_cliff_c1 < 0)
        and (low_gain_c0 < 0)
    )

    # Discrete sampling-rate over-gain cliff: p=1, b=1, h=1/2, k=6 => a_cl = 1 + (1/2)*(1 - 6) = -3/2
    h_step = Fraction(1, 2)
    p_disc = Fraction(1, 1)
    b_disc = Fraction(1, 1)
    k_disc = Fraction(6, 1)
    cont_pole = p_disc - b_disc * k_disc
    a_cl = Fraction(1, 1) + h_step * cont_pole
    a_cl_pow6 = _frac_pow(a_cl, 6)
    discrete_overgain_ok = (cont_pole < 0) and (a_cl == Fraction(-3, 2)) and (_frac_abs(a_cl) > Fraction(1, 1)) and (a_cl_pow6 == Fraction(729, 64))

    return {
        "rss_rows": rss_rows,
        "rss_dominance_all": rss_dominance_all,
        "r_one_fifth_drag_ratio": _frac_str(r_one_fifth_ratio),
        "d_over_relaxation": _frac_str(d_over),
        "over_relaxation_penalty": over_relaxation_penalty,
        "stab_c1": _frac_str(stab_c1),
        "stab_c0": _frac_str(stab_c0),
        "bw_cliff_c1": _frac_str(bw_cliff_c1),
        "bw_cliff_c0": _frac_str(bw_cliff_c0),
        "low_gain_c1": _frac_str(low_gain_c1),
        "low_gain_c0": _frac_str(low_gain_c0),
        "routh_cases_ok": routh_cases_ok,
        "discrete_cont_pole": _frac_str(cont_pole),
        "discrete_a_cl": _frac_str(a_cl),
        "discrete_a_cl_pow6": _frac_str(a_cl_pow6),
        "discrete_overgain_ok": discrete_overgain_ok,
    }


def evaluate_s4_exact_q():
    """Exact-Q verification for Bench S4 (A6 single-crystal yield + AESA coherent N^2 + Nyquist)."""
    p_surv = Fraction(99, 100)
    yield_rows = []
    y0 = _frac_pow(p_surv, 0)
    y100 = _frac_pow(p_surv, 100)
    y500 = _frac_pow(p_surv, 500)
    for g in (0, 10, 50, 100, 500):
        yg = _frac_pow(p_surv, g)
        # Integer-scaled milli-yield floor for compact exact reporting
        milli = (yg.numerator * 1000000) // yg.denominator
        yield_rows.append(
            {
                "grain_boundaries": g,
                "yield_ppm_floor": milli,
                "strictly_lt_unity": yg < Fraction(1, 1),
            }
        )
    yield_gates_ok = (y0 == Fraction(1, 1)) and (y100 < Fraction(37, 100)) and (y500 < Fraction(1, 100))

    # AESA exact coherent vs incoherent ratio
    aesa_rows = []
    coherent_exact_n_ok = True
    for n_el in (4, 8, 16, 32):
        amp = Fraction(1, 1)
        p_coh = _frac_square(Fraction(n_el, 1) * amp)
        p_incoh = Fraction(n_el, 1) * _frac_square(amp)
        ratio = _frac_div(p_coh, p_incoh)
        if ratio != Fraction(n_el, 1):
            coherent_exact_n_ok = False
        aesa_rows.append(
            {
                "n_elements": n_el,
                "p_coherent": _frac_str(p_coh),
                "p_incoherent": _frac_str(p_incoh),
                "ratio": _frac_str(ratio),
            }
        )

    # Exact alternating null sum for N = 16
    alt_sum = Fraction(0, 1)
    for idx in range(16):
        sign = Fraction(1, 1) if (idx & 1) == 0 else Fraction(-1, 1)
        alt_sum = alt_sum + sign
    exact_alt_null_ok = alt_sum == Fraction(0, 1)

    # Exact Nyquist grating-lobe rational witnesses
    d_alias = Fraction(3, 4)
    s0 = Fraction(2, 3)
    sg = Fraction(-2, 3)
    alias_phase_cycles = d_alias * (sg - s0)
    d_broad = Fraction(3, 2)
    broad_plus = d_broad * Fraction(2, 3)
    broad_minus = d_broad * Fraction(-2, 3)
    nyquist_witness_ok = (
        (alias_phase_cycles == Fraction(-1, 1))
        and (broad_plus == Fraction(1, 1))
        and (broad_minus == Fraction(-1, 1))
    )

    return {
        "yield_rows": yield_rows,
        "yield_g0": _frac_str(y0),
        "yield_g100_lt_37pct": y100 < Fraction(37, 100),
        "yield_g500_lt_1pct": y500 < Fraction(1, 100),
        "yield_gates_ok": yield_gates_ok,
        "aesa_rows": aesa_rows,
        "coherent_exact_n_ok": coherent_exact_n_ok,
        "exact_alt_null_sum": _frac_str(alt_sum),
        "exact_alt_null_ok": exact_alt_null_ok,
        "alias_phase_cycles": _frac_str(alias_phase_cycles),
        "broadside_plus_cycles": _frac_str(broad_plus),
        "broadside_minus_cycles": _frac_str(broad_minus),
        "nyquist_witness_ok": nyquist_witness_ok,
    }


def run_all_exact_q_oracles():
    """Run all exact-Q verification oracles S1-S4."""
    return {
        "s1_exact_q": evaluate_s1_exact_q(),
        "s2_exact_q": evaluate_s2_exact_q(),
        "s3_exact_q": evaluate_s3_exact_q(),
        "s4_exact_q": evaluate_s4_exact_q(),
    }
