"""Exact pure-Q arithmetic oracle for F1 and hypercar operators (F1-F6).

Zero floats, zero division operator (`/`), zero formatting interpolations,
strict closed-world exact rational arithmetic using only `int`, `fractions.Fraction`,
and `math.gcd`/`math.isqrt`.
"""

from fractions import Fraction
from math import gcd, isqrt


def q_div(a: Fraction, b: Fraction) -> Fraction:
    if b.numerator == 0:
        raise ZeroDivisionError("q_div denominator is zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_str(q: Fraction) -> str:
    return str(q.numerator) + "/" + str(q.denominator)


def q_rec(q: Fraction) -> dict:
    return {
        "num": int(q.numerator),
        "den": int(q.denominator),
        "str": q_str(q),
    }


def exact_ceil_div(r_val: int, m_val: int) -> int:
    if m_val <= 0:
        raise ValueError("m_val must be positive")
    return (r_val + m_val - 1) // m_val


def dist_1d(x: int, s: int) -> int:
    if x <= s:
        return s - x
    return x - s


def max_cover_dist_1d(n_cells: int, jets: list) -> int:
    if n_cells <= 0 or len(jets) == 0:
        raise ValueError("n_cells and jets must be non-empty")
    worst = 0
    for x in range(n_cells):
        best = dist_1d(x, jets[0])
        for j in jets[1:]:
            d = dist_1d(x, j)
            if d < best:
                best = d
        if best > worst:
            worst = best
    return worst


def oracle_f1_tji_covering() -> dict:
    n_cells = 96
    tau_knock = 12
    configs = [
        ("m1_endpoint", [0]),
        ("m1_center", [48]),
        ("m2_equi", [24, 72]),
        ("m4_equi", [12, 36, 60, 84]),
        ("m8_equi", [6, 18, 30, 42, 54, 66, 78, 90]),
        ("m8_clustered", [0, 1, 2, 3, 4, 5, 6, 7]),
    ]
    rows = {}
    for label, jets in configs:
        rad = max_cover_dist_1d(n_cells, jets)
        rows[label] = {
            "jet_count": len(jets),
            "max_cover_radius": rad,
            "survives_knock": rad <= tau_knock,
        }
    ratio_center_m1_to_m8 = Fraction(
        rows["m1_center"]["max_cover_radius"],
        rows["m8_equi"]["max_cover_radius"],
    )
    ratio_endpoint_m1_to_m8 = Fraction(
        rows["m1_endpoint"]["max_cover_radius"],
        rows["m8_equi"]["max_cover_radius"],
    )
    ceil_checks = []
    for m_val in (1, 2, 4, 8):
        cd = exact_ceil_div(48, m_val)
        ceil_checks.append({
            "m": m_val,
            "ceil_48_div_m": cd,
            "survives_knock": cd <= tau_knock,
        })
    return {
        "n_cells": n_cells,
        "tau_knock": tau_knock,
        "configs": rows,
        "ratio_center_m1_to_m8": q_rec(ratio_center_m1_to_m8),
        "ratio_endpoint_m1_to_m8": q_rec(ratio_endpoint_m1_to_m8),
        "ceil_checks": ceil_checks,
        "knock_separation_exact": (
            (not rows["m1_center"]["survives_knock"])
            and (not rows["m2_equi"]["survives_knock"])
            and rows["m4_equi"]["survives_knock"]
            and rows["m8_equi"]["survives_knock"]
        ),
        "clustered_fails_knock": not rows["m8_clustered"]["survives_knock"],
    }


def oracle_f2_freevalve_pneumatic() -> dict:
    t_steps = 24
    h_peak = 12
    ramp_r = 2
    bang_bang_profile = [h_peak for _ in range(t_steps)]
    triangle_profile = list(range(h_peak)) + list(range(h_peak, 0, -1))
    bang_bang_area = sum(bang_bang_profile)
    triangle_area = sum(triangle_profile)
    slew_trapezoid_area = (t_steps - ramp_r) * h_peak
    slew_loss = bang_bang_area - slew_trapezoid_area
    ratio_bb_to_tri = Fraction(bang_bang_area, triangle_area)
    ratio_trap_to_tri = Fraction(slew_trapezoid_area, triangle_area)

    k_stiff = 100
    m_steel = 4
    m_pneu = 1
    omega_sq_steel = Fraction(k_stiff, m_steel)
    omega_sq_pneu = Fraction(k_stiff, m_pneu)
    pneu_freq_sq_ratio = q_div(omega_sq_pneu, omega_sq_steel)

    return {
        "t_steps": t_steps,
        "h_peak": h_peak,
        "ramp_r": ramp_r,
        "bang_bang_area": bang_bang_area,
        "triangle_area": triangle_area,
        "slew_trapezoid_area": slew_trapezoid_area,
        "slew_loss": slew_loss,
        "ratio_bb_to_tri": q_rec(ratio_bb_to_tri),
        "ratio_trap_to_tri": q_rec(ratio_trap_to_tri),
        "omega_sq_steel": q_rec(omega_sq_steel),
        "omega_sq_pneu": q_rec(omega_sq_pneu),
        "pneumatic_freq_sq_ratio": q_rec(pneu_freq_sq_ratio),
        "slew_obstruction_positive": slew_loss > 0,
    }


def _solve_discrete_kkt(quanta_by_seg: list, budget: int) -> dict:
    n_seg = len(quanta_by_seg)
    all_items = []
    for seg_i in range(n_seg):
        tiers = quanta_by_seg[seg_i]
        for tier_k in range(len(tiers)):
            all_items.append((tiers[tier_k], seg_i, tier_k))
    # Sort descending by marginal gain, ascending by (seg_i, tier_k)
    all_items.sort(key=lambda item: (-item[0], item[1], item[2]))
    taken = all_items[:budget]
    untaken = all_items[budget:]
    alloc = [0 for _ in range(n_seg)]
    total_gain = Fraction(0, 1)
    for gain, seg_i, _ in taken:
        alloc[seg_i] = alloc[seg_i] + 1
        total_gain = total_gain + gain

    lambda_star = taken[-1][0] if len(taken) > 0 else Fraction(0, 1)
    max_untaken = untaken[0][0] if len(untaken) > 0 else Fraction(0, 1)
    kkt_threshold_holds = True
    for gain, _, _ in taken:
        if gain < lambda_star:
            kkt_threshold_holds = False
    for gain, _, _ in untaken:
        if gain > lambda_star:
            kkt_threshold_holds = False

    # Exhaustive pairwise swap audit
    improving_swaps = 0
    for i in range(n_seg):
        if alloc[i] <= 0:
            continue
        loss_i = quanta_by_seg[i][alloc[i] - 1]
        for j in range(n_seg):
            if i == j or alloc[j] >= len(quanta_by_seg[j]):
                continue
            gain_j = quanta_by_seg[j][alloc[j]]
            if gain_j > loss_i:
                improving_swaps = improving_swaps + 1

    return {
        "alloc": alloc,
        "total_gain": total_gain,
        "lambda_star": lambda_star,
        "max_untaken": max_untaken,
        "kkt_threshold_holds": kkt_threshold_holds,
        "improving_swaps": improving_swaps,
    }


def _quantisation_distortion(weights: list, bits: list) -> Fraction:
    total = Fraction(0, 1)
    for i in range(len(weights)):
        total = total + Fraction(weights[i], 1 << (2 * bits[i]))
    return total


def oracle_f3_kkt_costate() -> dict:
    # Task 3A: 16-segment F1 lap budget (B=16, uniform=1 each)
    base_sens = [64, 64, 48, 48, 32, 32, 16, 16, 4, 4, 2, 2, 1, 1, 1, 1]
    tier_mults = [Fraction(1, 1), Fraction(7, 8), Fraction(3, 4), Fraction(5, 8)]
    seg_quanta = []
    for w in base_sens:
        seg_quanta.append([Fraction(w, 1) * m for m in tier_mults])
    lap_kkt = _solve_discrete_kkt(seg_quanta, 16)
    lap_unif_gain = Fraction(0, 1)
    for i in range(len(base_sens)):
        lap_unif_gain = lap_unif_gain + seg_quanta[i][0]
    lap_gain_ratio = q_div(lap_kkt["total_gain"], lap_unif_gain)

    # Task 3B: 32-layer quantisation exact dyadic-Q mixed-precision bit allocation
    sq_weights = [64] * 4 + [16] * 4 + [4] * 8 + [1] * 16
    b_min = 2
    b_max = 8
    total_bits = 128
    extra_bits = total_bits - b_min * len(sq_weights)
    sq_quanta = []
    for w in sq_weights:
        drops = []
        for b in range(b_min, b_max):
            # Exact dyadic marginal distortion drop: w * (2^(-2b) - 2^(-2(b+1))) = 3*w / 2^(2b+2)
            drops.append(Fraction(3 * w, 1 << (2 * b + 2)))
        sq_quanta.append(drops)
    sq_sol = _solve_discrete_kkt(sq_quanta, extra_bits)
    bits_kkt = [b_min + c for c in sq_sol["alloc"]]
    bits_unif = [4 for _ in range(len(sq_weights))]
    # Inverted adversarial allocation: assign 6 bits to least sensitive, 2 bits to most sensitive
    bits_inv = [2] * 4 + [2] * 4 + [4] * 8 + [5] * 16
    d_unif = _quantisation_distortion(sq_weights, bits_unif)
    d_kkt = _quantisation_distortion(sq_weights, bits_kkt)
    d_inv = _quantisation_distortion(sq_weights, bits_inv)
    sq_distortion_reduction = q_div(d_unif, d_kkt)
    sq_inverted_penalty = q_div(d_inv, d_unif)

    # Homogeneous null (all weights = 1)
    hom_weights = [1 for _ in range(32)]
    hom_quanta = []
    for w in hom_weights:
        drops = []
        for b in range(b_min, b_max):
            drops.append(Fraction(3 * w, 1 << (2 * b + 2)))
        hom_quanta.append(drops)
    hom_sol = _solve_discrete_kkt(hom_quanta, extra_bits)
    hom_bits_kkt = [b_min + c for c in hom_sol["alloc"]]
    hom_d_unif = _quantisation_distortion(hom_weights, bits_unif)
    hom_d_kkt = _quantisation_distortion(hom_weights, hom_bits_kkt)
    hom_ratio = q_div(hom_d_unif, hom_d_kkt)

    # Task 3C: Bidirectional harvest+deploy with round-trip efficiency eta = 4/5
    eta = Fraction(4, 5)
    profit_net = eta * Fraction(10, 1) - Fraction(6, 1)
    deadband_net = eta * Fraction(5, 1) - Fraction(4, 1)
    deadband_transfer = Fraction(0, 1) if deadband_net <= Fraction(0, 1) else deadband_net

    return {
        "lap_16seg": {
            "budget": 16,
            "kkt_alloc": lap_kkt["alloc"],
            "kkt_gain": q_rec(lap_kkt["total_gain"]),
            "uniform_gain": q_rec(lap_unif_gain),
            "gain_ratio": q_rec(lap_gain_ratio),
            "lambda_star": q_rec(lap_kkt["lambda_star"]),
            "kkt_threshold_holds": lap_kkt["kkt_threshold_holds"],
            "improving_swaps": lap_kkt["improving_swaps"],
        },
        "quantisation_32layer": {
            "total_bits": total_bits,
            "bits_kkt": bits_kkt,
            "bits_uniform": bits_unif,
            "bits_inverted": bits_inv,
            "sum_bits_kkt": sum(bits_kkt),
            "sum_bits_uniform": sum(bits_unif),
            "sum_bits_inverted": sum(bits_inv),
            "d_uniform": q_rec(d_unif),
            "d_kkt": q_rec(d_kkt),
            "d_inverted": q_rec(d_inv),
            "distortion_reduction_ratio": q_rec(sq_distortion_reduction),
            "inverted_penalty_ratio": q_rec(sq_inverted_penalty),
            "lambda_star": q_rec(sq_sol["lambda_star"]),
            "kkt_threshold_holds": sq_sol["kkt_threshold_holds"],
            "improving_swaps": sq_sol["improving_swaps"],
        },
        "homogeneous_null": {
            "d_uniform": q_rec(hom_d_unif),
            "d_kkt": q_rec(hom_d_kkt),
            "ratio": q_rec(hom_ratio),
            "exact_zero_gain": hom_d_unif == hom_d_kkt,
        },
        "harvest_deploy_eta_4_5": {
            "eta": q_rec(eta),
            "spread_profitable_net": q_rec(profit_net),
            "deadband_net": q_rec(deadband_net),
            "deadband_optimal_transfer": q_rec(deadband_transfer),
            "profitable_positive": profit_net > Fraction(0, 1),
            "deadband_blocks_arbitrage": deadband_transfer == Fraction(0, 1),
        },
    }


def oracle_f4_smith_inerter() -> dict:
    # Exact-Q action-reaction, rigid-body common-mode invariance, and 2-DOF decoupling
    b_vals = [Fraction(1, 8), Fraction(1, 2), Fraction(3, 2), Fraction(4, 1)]
    accel_pairs = [
        (Fraction(0, 1), Fraction(0, 1)),
        (Fraction(5, 2), Fraction(5, 2)),
        (Fraction(7, 3), Fraction(-2, 3)),
        (Fraction(-4, 5), Fraction(9, 5)),
    ]
    shifts = [Fraction(1, 1), Fraction(-7, 4), Fraction(13, 3)]
    max_ar_residual = Fraction(0, 1)
    max_shift_residual = Fraction(0, 1)
    max_common_inerter_force = Fraction(0, 1)
    grounded_min_common_force = None

    for b in b_vals:
        for a1, a2 in accel_pairs:
            f2 = b * (a1 - a2)
            f1 = -f2
            ar_res = abs(f1 + f2)
            if ar_res > max_ar_residual:
                max_ar_residual = ar_res
            for d in shifts:
                f2_shifted = b * ((a1 + d) - (a2 + d))
                s_res = abs(f2_shifted - f2)
                if s_res > max_shift_residual:
                    max_shift_residual = s_res
        # Rigid-body common-mode test: a1 == a2 == a_common
        for a_common in (Fraction(1, 1), Fraction(5, 2), Fraction(-3, 4)):
            f_in = abs(b * (a_common - a_common))
            if f_in > max_common_inerter_force:
                max_common_inerter_force = f_in
            f_gr = abs(b * a_common)
            if grounded_min_common_force is None or f_gr < grounded_min_common_force:
                grounded_min_common_force = f_gr

    # 2-DOF common-mode sum decoupling exact residual
    m1, m2, k0, kc, b0 = Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(4, 1), Fraction(1, 8)
    x1, x2, a1, a2 = Fraction(3, 5), Fraction(-2, 5), Fraction(7, 2), Fraction(-3, 2)
    eq1 = m1 * a1 + k0 * x1 + kc * (x1 - x2) + b0 * (a1 - a2)
    eq2 = m2 * a2 + k0 * x2 - kc * (x1 - x2) - b0 * (a1 - a2)
    common_sum_res = abs((eq1 + eq2) - (m1 * a1 + m2 * a2 + k0 * (x1 + x2)))

    # Series vs parallel inertance exact rational check
    b1, b2 = Fraction(2, 1), Fraction(3, 1)
    b_parallel = b1 + b2
    b_series = q_div(b1 * b2, b1 + b2)

    # Undamped relative-mode frequency-squared ratio: omega_rel_sq(b=1/2) / omega_rel_sq(b=0) = m / (m + 2b)
    m_node = Fraction(1, 1)
    b_undamped = Fraction(1, 2)
    freq_sq_ratio = q_div(m_node, m_node + Fraction(2, 1) * b_undamped)

    return {
        "max_action_reaction_residual": q_rec(max_ar_residual),
        "max_translation_shift_residual": q_rec(max_shift_residual),
        "max_common_mode_inerter_force": q_rec(max_common_inerter_force),
        "min_common_mode_grounded_force": q_rec(grounded_min_common_force),
        "common_mode_2dof_decoupling_residual": q_rec(common_sum_res),
        "b_parallel": q_rec(b_parallel),
        "b_series": q_rec(b_series),
        "series_strictly_lt_min": b_series < b1 and b_series < b2,
        "undamped_freq_sq_ratio": q_rec(freq_sq_ratio),
        "action_reaction_exact_zero": max_ar_residual == Fraction(0, 1),
        "translation_invariance_exact_zero": (
            max_shift_residual == Fraction(0, 1)
            and max_common_inerter_force == Fraction(0, 1)
        ),
        "grounded_mass_breaks_invariance": grounded_min_common_force > Fraction(0, 1),
    }


def oracle_f5_kamm_torque_vectoring() -> dict:
    # Exact Pythagorean Kamm friction-circle witness: (12,5,13) vs (3,4,5)
    c_l, y_l, r_l = Fraction(13, 1), Fraction(5, 1), Fraction(12, 1)
    c_r, y_r, r_r = Fraction(5, 1), Fraction(4, 1), Fraction(3, 1)
    pyth_l_ok = r_l * r_l + y_l * y_l == c_l * c_l
    pyth_r_ok = r_r * r_r + y_r * y_r == c_r * c_r
    pyth_tv = r_l + r_r
    pyth_open = Fraction(2, 1) * min(r_l, r_r)
    pyth_ratio = q_div(pyth_tv, pyth_open)

    # Pure-longitudinal load-transfer sweep alpha in {0, 1/8, 1/4, 3/8, 1/2, 5/8, 3/4}
    alphas = [Fraction(k, 8) for k in range(7)]
    sweep = []
    for alpha in alphas:
        cap_l = Fraction(1, 1) + alpha
        cap_r = Fraction(1, 1) - alpha
        f_tv = cap_l + cap_r
        f_open = Fraction(2, 1) * min(cap_l, cap_r)
        excess = f_tv - f_open
        ratio = q_div(f_tv, f_open)
        sweep.append({
            "alpha": q_rec(alpha),
            "c_l": q_rec(cap_l),
            "c_r": q_rec(cap_r),
            "f_tv": q_rec(f_tv),
            "f_open": q_rec(f_open),
            "excess": q_rec(excess),
            "ratio": q_rec(ratio),
        })

    # Symmetric load null (alpha=0)
    sym_excess = Fraction(sweep[0]["excess"]["num"], sweep[0]["excess"]["den"])
    alpha34_ratio = Fraction(sweep[6]["ratio"]["num"], sweep[6]["ratio"]["den"])

    # Inner-wheel lateral saturation (y_R == c_R -> r_R == 0)
    sat_r_l = Fraction(12, 1)
    sat_r_r = Fraction(0, 1)
    sat_open = Fraction(2, 1) * min(sat_r_l, sat_r_r)
    sat_tv = sat_r_l + sat_r_r

    return {
        "pythagorean_witness": {
            "circle_l_exact": pyth_l_ok,
            "circle_r_exact": pyth_r_ok,
            "f_tv": q_rec(pyth_tv),
            "f_open": q_rec(pyth_open),
            "ratio": q_rec(pyth_ratio),
        },
        "load_transfer_sweep": sweep,
        "alpha34_ratio": q_rec(alpha34_ratio),
        "symmetric_null_zero_excess": sym_excess == Fraction(0, 1),
        "lateral_saturation": {
            "f_open": q_rec(sat_open),
            "f_tv": q_rec(sat_tv),
            "open_choked_to_zero": sat_open == Fraction(0, 1),
            "tv_retains_outer_capacity": sat_tv == Fraction(12, 1),
        },
    }


def oracle_f6_venturi_helmholtz_axial() -> dict:
    # F6a: Exact-Q discrete Venturi porpoising 2-cycle vs floor-clamp & damped relaxation
    h_stall = Fraction(10, 1)
    h_0 = Fraction(20, 1)
    h_low = Fraction(5, 1)
    h_clamp = Fraction(12, 1)

    h_unclamped = h_0
    min_step_amp = None
    for _ in range(100):
        h_next = h_0 if h_unclamped <= h_stall else h_low
        amp = abs(h_next - h_unclamped)
        if min_step_amp is None or amp < min_step_amp:
            min_step_amp = amp
        h_unclamped = h_next

    h_cl = h_0
    for _ in range(100):
        h_cl = h_0 if h_cl <= h_stall else (h_clamp if h_clamp >= h_low else h_low)
    clamp_next = h_0 if h_cl <= h_stall else (h_clamp if h_clamp >= h_low else h_low)
    clamp_residual = abs(clamp_next - h_cl)

    # Geometric damped contraction: h_{t+1} = (1/2) h_t + (1/2) h_eq with h_eq = 14 > h_stall
    h_eq = Fraction(14, 1)
    h_damp = h_0
    for _ in range(30):
        h_damp = Fraction(1, 2) * h_damp + Fraction(1, 2) * h_eq
    damp_residual = abs(h_damp - h_eq)

    # F6b: Helmholtz constructive wave scavenging (N=8, A=3)
    n_waves = 8
    amp_a = Fraction(3, 1)
    coh_sum = Fraction(n_waves, 1) * amp_a
    coh_energy = coh_sum * coh_sum
    incoh_energy = Fraction(n_waves, 1) * (amp_a * amp_a)
    helmholtz_energy_ratio = q_div(coh_energy, incoh_energy)

    alt_waves = [amp_a, -amp_a, amp_a, -amp_a, amp_a, -amp_a, amp_a, -amp_a]
    alt_sum = Fraction(0, 1)
    for v in alt_waves:
        alt_sum = alt_sum + v
    alt_energy = alt_sum * alt_sum

    # F6c: Axial-flux R^3 vs radial-flux R^2*L leverage
    sigma = Fraction(1, 1)
    cases = [
        ("pancake_3_to_1", Fraction(3, 1), Fraction(1, 1)),
        ("square_2_to_2", Fraction(2, 1), Fraction(2, 1)),
        ("slender_1_to_3", Fraction(1, 1), Fraction(3, 1)),
    ]
    axial_rows = {}
    for name, r_val, l_val in cases:
        t_ax = sigma * r_val * r_val * r_val
        t_rad = sigma * r_val * r_val * l_val
        ratio = q_div(t_ax, t_rad)
        axial_rows[name] = {
            "r": q_rec(r_val),
            "l": q_rec(l_val),
            "axial_torque": q_rec(t_ax),
            "radial_torque": q_rec(t_rad),
            "ratio": q_rec(ratio),
            "axial_dominates": t_ax > t_rad,
        }

    # Verify integer gcd/isqrt helper usage (exact Pythagorean norm check)
    norm_13 = isqrt(12 * 12 + 5 * 5)
    g_12_5 = gcd(12, 5)

    return {
        "venturi_discrete": {
            "unclamped_min_step_amp_100steps": q_rec(min_step_amp),
            "unclamped_final_h": q_rec(h_unclamped),
            "clamped_final_h": q_rec(h_cl),
            "clamped_fixed_point_residual": q_rec(clamp_residual),
            "damped_30step_residual": q_rec(damp_residual),
            "damped_below_1e_6": damp_residual < Fraction(1, 1000000),
            "unclamped_porpoises_forever": min_step_amp > Fraction(0, 1),
        },
        "helmholtz_phase": {
            "n_waves": n_waves,
            "coherent_sum": q_rec(coh_sum),
            "coherent_energy": q_rec(coh_energy),
            "incoherent_energy": q_rec(incoh_energy),
            "energy_ratio": q_rec(helmholtz_energy_ratio),
            "alternating_sum": q_rec(alt_sum),
            "alternating_energy": q_rec(alt_energy),
            "alternating_cancels_zero": alt_sum == Fraction(0, 1) and alt_energy == Fraction(0, 1),
        },
        "axial_flux_leverage": {
            "cases": axial_rows,
            "pancake_dominates": axial_rows["pancake_3_to_1"]["axial_dominates"],
            "square_equal": axial_rows["square_2_to_2"]["ratio"]["num"] == 1
            and axial_rows["square_2_to_2"]["ratio"]["den"] == 1,
            "slender_obstruction_radial_wins": not axial_rows["slender_1_to_3"]["axial_dominates"],
        },
        "pythagorean_gcd_check": {
            "norm_12_5": norm_13,
            "gcd_12_5": g_12_5,
        },
    }


def run_all_exact_oracles() -> dict:
    return {
        "f1_tji": oracle_f1_tji_covering(),
        "f2_freevalve": oracle_f2_freevalve_pneumatic(),
        "f3_kkt_costate": oracle_f3_kkt_costate(),
        "f4_smith_inerter": oracle_f4_smith_inerter(),
        "f5_kamm_tv": oracle_f5_kamm_torque_vectoring(),
        "f6_venturi_helmholtz_axial": oracle_f6_venturi_helmholtz_axial(),
    }
