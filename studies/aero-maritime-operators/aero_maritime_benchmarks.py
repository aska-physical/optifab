"""Floating-point comparisons with fixed random seeds."""

import math
import random


def run_s1_empirical():
    """Bench S1 empirical: AC75 100-angle wall sweep + Oswatitsch nonlinear multi-stage compression."""
    subcritical_pairs = (
        (1.0 / 10.0, 1.0 / 10.0),
        (1.0 / 8.0, 1.0 / 6.0),
        (1.0 / 5.0, 1.0 / 5.0),
        (1.0 / 4.0, 1.0 / 3.0),
        (1.0 / 2.0, 1.0 / 2.0),
        (3.0 / 5.0, 3.0 / 5.0),
    )
    subcritical_max_rel_err = 0.0
    subcritical_all_exceed_one = True
    for d1, d2 in subcritical_pairs:
        beta = math.atan(d1) + math.atan(d2)
        trig_opt = 1.0 / math.sin(beta)
        alg_opt = math.sqrt((1.0 + d1 * d1) * (1.0 + d2 * d2)) / (d1 + d2)
        rel_err = abs(trig_opt - alg_opt) / alg_opt
        if rel_err > subcritical_max_rel_err:
            subcritical_max_rel_err = rel_err
        if trig_opt <= 1.0:
            subcritical_all_exceed_one = False

    wall_pairs = (
        (1.0, 1.0),
        (1.0, 1.5),
        (2.0, 1.0),
        (1.5, 4.0 / 3.0),
    )
    wall_max_speed_ratio = 0.0
    wall_sweep_violations = 0
    for d1, d2 in wall_pairs:
        beta = math.atan(d1) + math.atan(d2)
        span = math.pi - beta
        sin_beta = math.sin(beta)
        for step in range(1, 101):
            phi = span * (step / 101.0)
            ratio = math.sin(phi) / sin_beta
            if ratio > wall_max_speed_ratio:
                wall_max_speed_ratio = ratio
            if ratio >= 1.0:
                wall_sweep_violations += 1

    # Oswatitsch nonlinear multi-stage progressive compression:
    # Midpoint tangent re-centered compression of f(x) = tanh(x) on [0.2, 1.0] (Delta = 0.8).
    # Exact integral of f(x) = ln(cosh(x)); local midpoint tangent error scales as O((Delta/N)^3) per stage,
    # so cumulative discrepancy across N stages scales as O(Delta^3 / N^2)!
    x_start = 0.2
    delta = 0.8
    stage_errors = {}
    for n_stages in (1, 2, 4, 8):
        h = delta / float(n_stages)
        cum_err = 0.0
        for j in range(n_stages):
            a = x_start + j * h
            b = a + h
            mid = 0.5 * (a + b)
            exact_int = math.log(math.cosh(b)) - math.log(math.cosh(a))
            # Integral of midpoint tangent T_j(x) = tanh(mid) + sech^2(mid)*(x - mid) over [a, b] equals h * tanh(mid)
            linear_int = h * math.tanh(mid)
            cum_err += abs(exact_int - linear_int)
        stage_errors[n_stages] = cum_err

    n4_gain = stage_errors[1] / stage_errors[4]
    n8_gain = stage_errors[1] / stage_errors[8]

    return {
        "subcritical_all_exceed_one": subcritical_all_exceed_one,
        "subcritical_trig_alg_max_rel_err": subcritical_max_rel_err,
        "wall_sweep_max_speed_ratio": wall_max_speed_ratio,
        "wall_sweep_violations": wall_sweep_violations,
        "multistage_err_n1": stage_errors[1],
        "multistage_err_n2": stage_errors[2],
        "multistage_err_n4": stage_errors[4],
        "multistage_err_n8": stage_errors[8],
        "multistage_n4_gain": n4_gain,
        "multistage_n8_gain": n8_gain,
    }


def _rotor_stator_low_band_tonal_power(b_cnt, v_cnt, sigma=0.03, n_grid=1024, max_k=31):
    """Compute low-order (k=1..max_k) tonal harmonic power of Gaussian-smoothed blade-vane wake train."""
    # Exact Fourier coefficient of wrapped Gaussian pulse of width sigma centered at theta_0 is
    # exp(-0.5 * (k * sigma)^2) * exp(-i * k * theta_0).
    # Summing over all B*V coincidences factors cleanly!
    total_power = 0.0
    for k in range(1, max_k + 1):
        re_b = 0.0
        im_b = 0.0
        for j in range(b_cnt):
            ang = 2.0 * math.pi * k * j / float(b_cnt)
            re_b += math.cos(ang)
            im_b += math.sin(ang)
        re_v = 0.0
        im_v = 0.0
        for r in range(v_cnt):
            ang = -2.0 * math.pi * k * r / float(v_cnt)
            re_v += math.cos(ang)
            im_v += math.sin(ang)
        # Product magnitude squared normalized by (B*V)^2, weighted by Gaussian wake envelope
        mag_sq = (re_b * re_b + im_b * im_b) * (re_v * re_v + im_v * im_v)
        # Normalize per blade-vane interaction count (B*V) so fair across (8,8) vs (7,11)
        norm_pow = (mag_sq / float(b_cnt * v_cnt)) * math.exp(-(k * sigma) * (k * sigma))
        total_power += norm_pow
    # Also compute discrete grid peak-to-mean spike ratio on n_grid points for physical verification
    two_pi = 2.0 * math.pi
    inv_2sig2 = 1.0 / (2.0 * sigma * sigma)
    coinc_angles = []
    for j in range(b_cnt):
        for r in range(v_cnt):
            ang = (two_pi * r / float(v_cnt) - two_pi * j / float(b_cnt)) % two_pi
            coinc_angles.append(ang)
    peak_val = 0.0
    sum_val = 0.0
    for idx in range(n_grid):
        th = two_pi * idx / float(n_grid)
        val = 0.0
        for c_ang in coinc_angles:
            diff = abs(th - c_ang)
            if diff > math.pi:
                diff = two_pi - diff
            if diff < 5.0 * sigma:
                val += math.exp(-(diff * diff) * inv_2sig2)
        val_norm = val / float(b_cnt * v_cnt)
        sum_val += val_norm
        if val_norm > peak_val:
            peak_val = val_norm
    mean_val = sum_val / float(n_grid)
    crest_ratio = peak_val / mean_val if mean_val > 0.0 else 0.0
    return total_power, crest_ratio


def _dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def _norm2(u):
    return math.sqrt(_dot(u, u))


def _gram_schmidt(vecs):
    basis = []
    for raw in vecs:
        v = list(raw)
        for q in basis:
            proj = _dot(q, v)
            v = [v[i] - proj * q[i] for i in range(len(v))]
        # Second pass (re-orthogonalization) for machine precision
        for q in basis:
            proj = _dot(q, v)
            v = [v[i] - proj * q[i] for i in range(len(v))]
        nrm = _norm2(v)
        basis.append([x / nrm for x in v])
    return basis


def run_s2_empirical():
    """Bench S2 empirical: Rotor-stator tonal spectrum + PC-WSC orthogonal projection twin."""
    sync_pow, sync_crest = _rotor_stator_low_band_tonal_power(8, 8)
    shared_pow, shared_crest = _rotor_stator_low_band_tonal_power(8, 12)
    coprime_pow, coprime_crest = _rotor_stator_low_band_tonal_power(7, 11)
    # Add tiny floor 1e-18 only when computing finite ratio if exact 0.0
    tonal_suppression = sync_pow / max(coprime_pow, 1e-18)

    # PC-WSC Dual-Gram orthogonal projection twin: d=32, r_benign=12
    rng = random.Random(20261206)
    dim = 32
    r_benign = 12
    raw_basis = [[rng.gauss(0.0, 1.0) for _ in range(dim)] for _ in range(r_benign)]
    u_b = _gram_schmidt(raw_basis)
    # Verify orthonormality
    max_orth_err = 0.0
    for i in range(r_benign):
        for j in range(r_benign):
            target = 1.0 if i == j else 0.0
            err = abs(_dot(u_b[i], u_b[j]) - target)
            if err > max_orth_err:
                max_orth_err = err

    raw_delta = [rng.gauss(0.0, 1.0) for _ in range(dim)]
    d_nrm = _norm2(raw_delta)
    delta = [x / d_nrm for x in raw_delta]

    # Projection onto benign subspace U_b and orthogonal complement P_null
    coords_b = [_dot(q, delta) for q in u_b]
    p_null_delta = list(delta)
    for idx in range(r_benign):
        c = coords_b[idx]
        q = u_b[idx]
        p_null_delta = [p_null_delta[i] - c * q[i] for i in range(dim)]

    benign_leakage_projected = math.sqrt(sum(_dot(q, p_null_delta) ** 2 for q in u_b))
    e_benign = sum(c * c for c in coords_b)
    e_null = _dot(p_null_delta, p_null_delta)
    parseval_err = abs((e_benign + e_null) - _dot(delta, delta))

    # Isotropic unit-norm scatter baseline (64 seeded draws)
    iso_leakages = []
    for _ in range(64):
        v = [rng.gauss(0.0, 1.0) for _ in range(dim)]
        vn = _norm2(v)
        vu = [x / vn for x in v]
        leak = math.sqrt(sum(_dot(q, vu) ** 2 for q in u_b))
        iso_leakages.append(leak)
    isotropic_mean_benign_leakage = sum(iso_leakages) / float(len(iso_leakages))

    return {
        "sync_8_8_low_band_tonal_power": sync_pow,
        "shared_8_12_low_band_tonal_power": shared_pow,
        "coprime_7_11_low_band_tonal_power": coprime_pow,
        "coprime_vs_sync_tonal_suppression": tonal_suppression,
        "sync_8_8_crest_ratio": sync_crest,
        "shared_8_12_crest_ratio": shared_crest,
        "coprime_7_11_crest_ratio": coprime_crest,
        "pcwsc_basis_orthonorm_err": max_orth_err,
        "pcwsc_benign_leakage": benign_leakage_projected,
        "isotropic_mean_benign_leakage": isotropic_mean_benign_leakage,
        "pcwsc_parseval_err": parseval_err,
    }


def _simulate_fbw_rk4(p_pole, wa, k_gain, t_end=4.0, dt=0.002):
    """Fixed-step RK4 integration of x' = p*x - u, u' = wa*(K*x - u) from (1.0, 0.0)."""
    x = 1.0
    u = 0.0
    n_steps = int(round(t_end / dt))
    max_abs_x = abs(x)
    for _ in range(n_steps):
        k1x = p_pole * x - u
        k1u = wa * (k_gain * x - u)

        x2 = x + 0.5 * dt * k1x
        u2 = u + 0.5 * dt * k1u
        k2x = p_pole * x2 - u2
        k2u = wa * (k_gain * x2 - u2)

        x3 = x + 0.5 * dt * k2x
        u3 = u + 0.5 * dt * k2u
        k3x = p_pole * x3 - u3
        k3u = wa * (k_gain * x3 - u3)

        x4 = x + dt * k3x
        u4 = u + dt * k3u
        k4x = p_pole * x4 - u4
        k4u = wa * (k_gain * x4 - u4)

        x += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x)
        u += (dt / 6.0) * (k1u + 2.0 * k2u + 2.0 * k3u + k4u)
        ax = abs(x)
        if ax > max_abs_x:
            max_abs_x = ax
        if ax > 1e6:
            break
    return abs(x), max_abs_x


def _bode_sensitivity_mag(w, p_pole, wa, k_gain):
    """|S(jw)| for L(s) = K*wa / ((s - p)*(s + wa))."""
    num_sq = (w * w + p_pole * p_pole) * (w * w + wa * wa)
    den_re = (k_gain - p_pole) * wa - w * w
    den_im = (wa - p_pole) * w
    den_sq = den_re * den_re + den_im * den_im
    return math.sqrt(num_sq / den_sq)


def _simpson_integral(fn, a, b, n_even):
    h = (b - a) / float(n_even)
    acc = fn(a) + fn(b)
    for i in range(1, n_even):
        w = 4.0 if (i & 1) == 1 else 2.0
        acc += w * fn(a + i * h)
    return acc * (h / 3.0)


def run_s3_empirical():
    """Bench S3 empirical: Stabilized RSS vs bandwidth/low-gain cliffs + Bode waterbed integral."""
    p_pole = 2.0
    stab_tail, stab_peak = _simulate_fbw_rk4(p_pole=p_pole, wa=10.0, k_gain=8.0, t_end=4.0)
    bw_cliff_tail, bw_cliff_peak = _simulate_fbw_rk4(p_pole=p_pole, wa=1.5, k_gain=40.0, t_end=12.0)
    low_gain_tail, low_gain_peak = _simulate_fbw_rk4(p_pole=p_pole, wa=10.0, k_gain=1.5, t_end=12.0)

    # Bode sensitivity integral: int_0^inf ln|S(jw)| dw = pi * p = 2*pi
    def log_s(w):
        return math.log(_bode_sensitivity_mag(w, p_pole, 10.0, 8.0))

    int_zone1 = _simpson_integral(log_s, 0.0, 200.0, 4000)
    int_zone2 = _simpson_integral(log_s, 200.0, 20000.0, 4000)
    bode_integral_num = int_zone1 + int_zone2
    bode_integral_exact = math.pi * p_pole
    bode_rel_err = abs(bode_integral_num - bode_integral_exact) / bode_integral_exact

    # Peak sensitivity ||S||_inf
    peak_s = 0.0
    for idx in range(0, 2001):
        w = 0.02 * idx
        val = _bode_sensitivity_mag(w, p_pole, 10.0, 8.0)
        if val > peak_s:
            peak_s = val

    return {
        "stabilized_rss_tail": stab_tail,
        "stabilized_rss_peak": stab_peak,
        "bandwidth_cliff_tail": bw_cliff_tail,
        "bandwidth_cliff_peak": bw_cliff_peak,
        "low_gain_cliff_tail": low_gain_tail,
        "low_gain_cliff_peak": low_gain_peak,
        "bode_integral_numerical": bode_integral_num,
        "bode_integral_exact": bode_integral_exact,
        "bode_integral_rel_err": bode_rel_err,
        "bode_waterbed_peak_s": peak_s,
    }


def _ula_array_factor_mag(n_el, d_over_lam, u, u0):
    re = 0.0
    im = 0.0
    step = 2.0 * math.pi * d_over_lam * (u - u0)
    for n in range(n_el):
        ang = n * step
        re += math.cos(ang)
        im += math.sin(ang)
    return math.sqrt(re * re + im * im)


def run_s4_empirical():
    """Bench S4 empirical: AESA null steering, Nyquist sidelobe bound, aliasing cliff, & random-phase null."""
    n_el = 16
    n_sq = float(n_el * n_el)

    # Exact DFT null steering (d = 0.5*lam, u0 = 0, nulls at u_k = 2*k / N for k=1..7)
    max_null_mag = 0.0
    for k in range(1, 8):
        u_null = 2.0 * k / float(n_el)
        mag = _ula_array_factor_mag(n_el, 0.5, u_null, 0.0)
        if mag > max_null_mag:
            max_null_mag = mag

    # Nyquist-safe d = 0.5*lam steered to u0 = 2/3
    u0 = 2.0 / 3.0
    first_null_halfwidth = 1.0 / (n_el * 0.5)  # 0.125
    max_nyquist_sidelobe_ratio = 0.0
    for idx in range(2001):
        u = -1.0 + 2.0 * (idx / 2000.0)
        if abs(u - u0) >= first_null_halfwidth:
            mag = _ula_array_factor_mag(n_el, 0.5, u, u0)
            ratio = (mag * mag) / n_sq
            if ratio > max_nyquist_sidelobe_ratio:
                max_nyquist_sidelobe_ratio = ratio

    # Nyquist violation d = 0.75*lam steered to u0 = 2/3 -> phantom grating lobe at u_g = -2/3
    u_phantom = -2.0 / 3.0
    alias_mag = _ula_array_factor_mag(n_el, 0.75, u_phantom, u0)
    alias_phantom_power_ratio = (alias_mag * alias_mag) / n_sq

    # Broadside violation d = 1.5*lam, u0 = 0 -> two phantom grating lobes at u_g = +-2/3
    broad_plus_mag = _ula_array_factor_mag(n_el, 1.5, 2.0 / 3.0, 0.0)
    broad_minus_mag = _ula_array_factor_mag(n_el, 1.5, -2.0 / 3.0, 0.0)
    broadside_plus_ratio = (broad_plus_mag * broad_plus_mag) / n_sq
    broadside_minus_ratio = (broad_minus_mag * broad_minus_mag) / n_sq

    # matched random-phase null (256 deterministic trials)
    rng = random.Random(20261206)
    n_trials = 256
    rand_pow_sum = 0.0
    for _ in range(n_trials):
        re = 0.0
        im = 0.0
        for _ in range(n_el):
            phi = rng.uniform(0.0, 2.0 * math.pi)
            re += math.cos(phi)
            im += math.sin(phi)
        rand_pow_sum += re * re + im * im
    random_phase_mean_power = rand_pow_sum / float(n_trials)
    random_phase_rel_err_vs_n = abs(random_phase_mean_power - float(n_el)) / float(n_el)
    random_phase_collapse_ratio = n_sq / random_phase_mean_power

    return {
        "n_elements": n_el,
        "max_dft_null_magnitude": max_null_mag,
        "nyquist_d05_max_sidelobe_ratio": max_nyquist_sidelobe_ratio,
        "alias_d075_phantom_power_ratio": alias_phantom_power_ratio,
        "broadside_d15_plus_ratio": broadside_plus_ratio,
        "broadside_d15_minus_ratio": broadside_minus_ratio,
        "random_phase_trials": n_trials,
        "random_phase_mean_power": random_phase_mean_power,
        "random_phase_rel_err_vs_n": random_phase_rel_err_vs_n,
        "random_phase_collapse_ratio": random_phase_collapse_ratio,
    }


def run_all_empirical_benchmarks():
    """Run all deterministic CPU empirical benchmarks S1-S4."""
    return {
        "s1_empirical": run_s1_empirical(),
        "s2_empirical": run_s2_empirical(),
        "s3_empirical": run_s3_empirical(),
        "s4_empirical": run_s4_empirical(),
    }
