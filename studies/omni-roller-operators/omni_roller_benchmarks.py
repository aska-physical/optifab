"""Seeded numerical simulations and exact wheel benchmarks."""

import math
import random


def _dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def _norm2(u):
    return math.sqrt(_dot(u, u))


def _gram_schmidt(rows):
    basis = []
    for raw in rows:
        vec = list(raw)
        # Double classical Gram-Schmidt for machine-precision orthogonality
        for _ in range(2):
            for q in basis:
                proj = _dot(q, vec)
                vec = [vec[i] - proj * q[i] for i in range(len(vec))]
        nrm = _norm2(vec)
        if nrm <= 1e-12:
            raise ValueError("Rank-deficient basis in _gram_schmidt")
        basis.append([x / nrm for x in vec])
    return basis


def _rk4_unicycle_arc(x, y, th, v, omega, duration, n_steps):
    """Exact RK4 integration of unicycle ODE: x' = v cos(th), y' = v sin(th), th' = omega."""
    h = duration / n_steps
    for _ in range(n_steps):
        k1x = v * math.cos(th)
        k1y = v * math.sin(th)
        k1t = omega

        th2 = th + 0.5 * h * k1t
        k2x = v * math.cos(th2)
        k2y = v * math.sin(th2)
        k2t = omega

        th3 = th + 0.5 * h * k2t
        k3x = v * math.cos(th3)
        k3y = v * math.sin(th3)
        k3t = omega

        th4 = th + h * k3t
        k4x = v * math.cos(th4)
        k4y = v * math.sin(th4)
        k4t = omega

        x += (h / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x)
        y += (h / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y)
        th += (h / 6.0) * (k1t + 2.0 * k2t + 2.0 * k3t + k4t)
    return x, y, th


def _rot_x(a, p):
    c, s = math.cos(a), math.sin(a)
    return (p[0], c * p[1] - s * p[2], s * p[1] + c * p[2])


def _rot_z(a, p):
    c, s = math.cos(a), math.sin(a)
    return (c * p[0] - s * p[1], s * p[0] + c * p[1], p[2])


def run_r1_benchmarks(oracle):
    exact = oracle.eval_r1_pfaffian_and_holonomy()
    exact_s2 = oracle.eval_r5_spherical_cayley()

    # Numerical unicycle ODE parallel parking at R = 1.0, delta = 0.01
    R = 1.0
    delta = 0.01
    # 1) 2-arc forward lateral shift: (0,0,0) -> (2 R sin(phi), delta, 0)
    phi2 = 2.0 * math.asin(math.sqrt(delta / (4.0 * R)))
    x, y, th = _rk4_unicycle_arc(0.0, 0.0, 0.0, 1.0, 1.0 / R, R * phi2, 400)
    x, y, th = _rk4_unicycle_arc(x, y, th, 1.0, -1.0 / R, R * phi2, 400)
    two_arc_length = 2.0 * R * phi2
    two_arc_y_err = abs(y - delta)
    two_arc_th_err = abs(th)
    two_arc_penalty = two_arc_length / delta

    # 2) Full 4-arc Reeds-Shepp parallel park returning to exact (0, delta, 0)
    phi4 = 2.0 * math.asin(math.sqrt(delta / (8.0 * R)))
    px, py, pth = _rk4_unicycle_arc(0.0, 0.0, 0.0, 1.0, 1.0 / R, R * phi4, 400)
    px, py, pth = _rk4_unicycle_arc(px, py, pth, 1.0, -1.0 / R, R * phi4, 400)
    px, py, pth = _rk4_unicycle_arc(px, py, pth, -1.0, -1.0 / R, R * phi4, 400)
    px, py, pth = _rk4_unicycle_arc(px, py, pth, -1.0, 1.0 / R, R * phi4, 400)
    four_arc_length = 4.0 * R * phi4
    four_arc_target_err = math.sqrt(px * px + (py - delta) ** 2 + pth * pth)
    four_arc_penalty = four_arc_length / delta

    # 3) S^2 holonomic 1-step tangent vs restricted (Lx, Lz) commutator
    # Starting at north pole p0 = (0, 0, 1), reach geodesic shift delta_s = 0.02 along +x
    # using restricted generators R_x and R_z: R_x(-a) R_z(a) R_x(a) p0
    # R_x(a)(0,0,1) = (0, -sin(a), cos(a))
    # R_z(a)(0, -sin(a), cos(a)) = (sin^2(a), -sin(a)cos(a), cos(a))
    # R_x(-a) brings y back close to 0 while x stays sin^2(a)!
    delta_s = 0.02
    a = math.asin(math.sqrt(delta_s))
    p = (0.0, 0.0, 1.0)
    p = _rot_x(a, p)
    p = _rot_z(a, p)
    p = _rot_x(-a, p)
    # Remove tiny residual y tilt with a small R_x correction
    y_corr = math.atan2(p[1], p[2])
    p = _rot_x(y_corr, p)
    p_norm_err = abs(_norm2(p) - 1.0)
    geodesic_achieved = math.acos(max(-1.0, min(1.0, p[2])))
    nonhol_sphere_path = 2.0 * a + a + abs(y_corr)
    sphere_advantage = nonhol_sphere_path / geodesic_achieved

    return {
        "exact_q": exact,
        "exact_q_s2": exact_s2,
        "numerical": {
            "delta": delta,
            "radius": R,
            "two_arc_length": round(two_arc_length, 10),
            "two_arc_y_err": two_arc_y_err,
            "two_arc_th_err": two_arc_th_err,
            "two_arc_penalty": round(two_arc_penalty, 10),
            "four_arc_length": round(four_arc_length, 10),
            "four_arc_target_err": four_arc_target_err,
            "four_arc_penalty": round(four_arc_penalty, 10),
            "holonomic_length": delta,
            "holonomic_penalty": 1.0,
            "sphere_geodesic_achieved": round(geodesic_achieved, 10),
            "sphere_nonhol_path": round(nonhol_sphere_path, 10),
            "sphere_holonomic_advantage": round(sphere_advantage, 10),
            "sphere_norm_err": p_norm_err,
        },
    }


def run_r2_benchmarks(oracle):
    exact = oracle.eval_r2_nullspace_and_singularities()

    # Empirical PC-WSC Dual-Gram orthogonal projection twin: d = 32, r_b = 12
    rng = random.Random(20261206)
    dim = 32
    r_b = 12
    raw_basis = [[rng.gauss(0.0, 1.0) for _ in range(dim)] for _ in range(r_b)]
    u_b = _gram_schmidt(raw_basis)
    max_orth_err = 0.0
    for i in range(r_b):
        for j in range(r_b):
            target = 1.0 if i == j else 0.0
            err = abs(_dot(u_b[i], u_b[j]) - target)
            if err > max_orth_err:
                max_orth_err = err

    raw_delta = [rng.gauss(0.0, 1.0) for _ in range(dim)]
    d_nrm = _norm2(raw_delta)
    delta = [x / d_nrm for x in raw_delta]

    coords_b = [_dot(q, delta) for q in u_b]
    p_null_delta = list(delta)
    for idx in range(r_b):
        c = coords_b[idx]
        q = u_b[idx]
        p_null_delta = [p_null_delta[i] - c * q[i] for i in range(dim)]

    benign_leakage_projected = math.sqrt(sum(_dot(q, p_null_delta) ** 2 for q in u_b))
    e_b = sum(c * c for c in coords_b)
    e_null = _dot(p_null_delta, p_null_delta)
    parseval_err = abs((e_b + e_null) - _dot(delta, delta))

    # Isotropic unit-norm baseline (64 seeded draws)
    iso_leakages = []
    for _ in range(64):
        w = [rng.gauss(0.0, 1.0) for _ in range(dim)]
        wn = _norm2(w)
        w = [x / wn for x in w]
        iso_leakages.append(math.sqrt(sum(_dot(q, w) ** 2 for q in u_b)))
    isotropic_benign_leakage = sum(iso_leakages) / len(iso_leakages)

    return {
        "exact_q": exact,
        "pcwsc_empirical": {
            "dim": dim,
            "r_benign": r_b,
            "max_orthonormality_err": max_orth_err,
            "benign_leakage_projected": benign_leakage_projected,
            "isotropic_benign_leakage_mean": round(isotropic_benign_leakage, 10),
            "parseval_err": parseval_err,
            "e_benign": round(e_b, 10),
            "e_null": round(e_null, 10),
        },
    }


def _wheel_plant_response(u_cmd, deadzone_b, kamm_f):
    """Actuator model with gear backlash deadzone [-b, b] and Kamm friction-circle clip [-F, F]."""
    out = []
    dz_hits = 0
    kamm_clips = 0
    for u in u_cmd:
        au = abs(u)
        if au <= deadzone_b:
            out.append(0.0)
            dz_hits += 1
        elif au > kamm_f:
            out.append(kamm_f if u > 0.0 else -kamm_f)
            kamm_clips += 1
        else:
            out.append(u)
    return out, dz_hits, kamm_clips


def _mec_fwd_f(u):
    return (
        0.25 * (u[0] + u[1] + u[2] + u[3]),
        0.25 * (-u[0] + u[1] - u[2] + u[3]),
        0.25 * (-u[0] - u[1] + u[2] + u[3]),
    )


def _mec_mp_f(v):
    vx, vy, w = v
    return (vx - vy - w, vx + vy - w, vx - vy + w, vx + vy + w)


def run_r3_benchmarks(oracle):
    exact = oracle.eval_r3_preload_and_kamm()

    # Deterministic 100-step diagonal backlash + Kamm friction-circle simulation
    b = 0.25
    F_max = 3.0
    n_steps = 100
    n0 = (1.0, -1.0, -1.0, 1.0)

    def _sim(alpha):
        sq_err_sum = 0.0
        total_dz = 0
        total_clips = 0
        effort_sum = 0.0
        for k in range(n_steps):
            ripple = 0.15 * math.cos(2.0 * math.pi * k / 10.0)
            v_cmd = (1.0 + ripple, 1.0 - ripple, 0.0)
            u_star = _mec_mp_f(v_cmd)
            u_cmd = tuple(u_star[i] + alpha * n0[i] for i in range(4))
            u_eff, dz, clips = _wheel_plant_response(u_cmd, b, F_max)
            v_act = _mec_fwd_f(u_eff)
            err_sq = sum((v_act[j] - v_cmd[j]) ** 2 for j in range(3))
            sq_err_sum += err_sq
            total_dz += dz
            total_clips += clips
            effort_sum += sum(x * x for x in u_cmd)
        rmse = math.sqrt(sq_err_sum / n_steps)
        return {
            "alpha": alpha,
            "tracking_rmse": round(rmse, 12),
            "deadzone_hits": total_dz,
            "kamm_clips": total_clips,
            "mean_effort_sq": round(effort_sum / n_steps, 10),
        }

    sim_zero = _sim(0.0)
    sim_ctrl = _sim(0.6)
    sim_over = _sim(1.5)
    rmse_drop_ratio = sim_zero["tracking_rmse"] / max(sim_ctrl["tracking_rmse"], 1e-12)

    return {
        "exact_q": exact,
        "backlash_sim": {
            "steps": n_steps,
            "deadzone_b": b,
            "kamm_F": F_max,
            "min_norm_alpha0": sim_zero,
            "controlled_preload": sim_ctrl,
            "over_preload_kamm_clip": sim_over,
            "rmse_drop_ratio": round(rmse_drop_ratio, 6),
        },
    }


def _axial_to_xy_f(q, r):
    return (2.0 * q + r, math.sqrt(3.0) * r)


def run_r4_benchmarks(oracle):
    exact = oracle.eval_r4_hex_roller_bed()

    # 3 disjoint 7-cell rosettes, 21 active cells (diverging collision-free sorting lanes)
    rosette = ((0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
    payloads = [
        ("A", (0, 0), (2.0, 0.0), 0.5),
        ("B", (-5, 0), (-1.0, 1.0), -0.5),
        ("C", (0, -5), (0.0, -2.0), 0.0),
    ]

    # Multi-step separation margin (10 steps, dt = 0.25)
    dt = 0.25
    centers = {name: _axial_to_xy_f(cq, cr) for name, (cq, cr), _, _ in payloads}
    min_sep = 1e9
    for _step in range(10):
        for name, _, vp, _ in payloads:
            cx, cy = centers[name]
            centers[name] = (cx + dt * vp[0], cy + dt * vp[1])
        names = [p[0] for p in payloads]
        for i in range(len(names)):
            for j in range(i + 1, len(names)):
                ax, ay = centers[names[i]]
                bx, by = centers[names[j]]
                d = math.hypot(ax - bx, ay - by)
                if d < min_sep:
                    min_sep = d

    # Build exact programmed velocity vectors on all 21 cells
    cell_records = []
    by_payload = {}
    for name, (cq, cr), vp, omega in payloads:
        bx, by = _axial_to_xy_f(cq, cr)
        recs = []
        for dq, dr in rosette:
            px, py = _axial_to_xy_f(cq + dq, cr + dr)
            rx, ry = px - bx, py - by
            vx = vp[0] - omega * ry
            vy = vp[1] + omega * rx
            rec = (name, (cq + dq, cr + dr), (rx, ry), (vx, vy))
            recs.append(rec)
            cell_records.append(rec)
        by_payload[name] = (vp, omega, recs)

    total_prog_energy = sum(vx * vx + vy * vy for _, _, _, (vx, vy) in cell_records)

    # R5 Control 1: Optimal uniform single-belt conveyor (mean velocity across all 21 cells)
    mean_vx = sum(vx for _, _, _, (vx, _) in cell_records) / len(cell_records)
    mean_vy = sum(vy for _, _, _, (_, vy) in cell_records) / len(cell_records)
    uniform_sq_err = sum((mean_vx - vx) ** 2 + (mean_vy - vy) ** 2 for _, _, _, (vx, vy) in cell_records)
    # Differential target energy relative to global mean equals uniform_sq_err identically
    uniform_energy_matched_scale = math.sqrt(total_prog_energy / max(len(cell_records) * (mean_vx ** 2 + mean_vy ** 2), 1e-12))
    u_em_vx = mean_vx * uniform_energy_matched_scale
    u_em_vy = mean_vy * uniform_energy_matched_scale
    uniform_em_sq_err = sum((u_em_vx - vx) ** 2 + (u_em_vy - vy) ** 2 for _, _, _, (vx, vy) in cell_records)

    # R5 Control 2: 256-trial strictly matched-energy, matched-per-footprint-mean, matched-speed-multiset null
    # Permute the 6 outer rosette cell velocities within each rotating payload footprint (A and B).
    # Preserves: (i) exact total kinetic energy, (ii) exact per-footprint mean velocity, (iii) exact speed multiset!
    rng = random.Random(20261206)
    n_trials = 256
    scrub_trials = []
    omega_err_ratio_trials = []
    max_energy_mismatch = 0.0
    max_mean_vel_mismatch = 0.0

    for _ in range(n_trials):
        trial_scrub = 0.0
        trial_energy = 0.0
        trial_omega_err_sq = 0.0
        target_omega_sq = 0.0
        for name in ("A", "B", "C"):
            vp, omega, recs = by_payload[name]
            center_rec = recs[0]
            outer_recs = recs[1:]
            outer_vels = [r[3] for r in outer_recs]
            perm_vels = list(outer_vels)
            rng.shuffle(perm_vels)
            assigned = [center_rec[3]] + perm_vels
            # Check exact mean velocity preservation
            mvx = sum(v[0] for v in assigned) / 7.0
            mvy = sum(v[1] for v in assigned) / 7.0
            mm = math.hypot(mvx - vp[0], mvy - vp[1])
            if mm > max_mean_vel_mismatch:
                max_mean_vel_mismatch = mm
            # Compute intra-footprint scrub & induced angular rate omega_eff = torque / 24
            torque = 0.0
            for idx, rec in enumerate(recs):
                rx, ry = rec[2]
                tvx, tvy = rec[3]
                avx, avy = assigned[idx]
                trial_energy += avx * avx + avy * avy
                trial_scrub += (avx - tvx) ** 2 + (avy - tvy) ** 2
                torque += rx * avy - ry * avx
            omega_eff = torque / 24.0
            trial_omega_err_sq += (omega_eff - omega) ** 2
            target_omega_sq += omega * omega
        em = abs(trial_energy - total_prog_energy)
        if em > max_energy_mismatch:
            max_energy_mismatch = em
        scrub_trials.append(trial_scrub)
        omega_err_ratio_trials.append(math.sqrt(trial_omega_err_sq / target_omega_sq))

    mean_null_scrub = sum(scrub_trials) / n_trials
    mean_null_omega_err_ratio = sum(omega_err_ratio_trials) / n_trials

    # R5 Control 3: Aligned 1-DOF non-holonomic bed (vy forced to 0 on all 21 cells)
    bed_1dof_sq_err = sum(vy * vy for _, _, _, (_, vy) in cell_records)
    bed_1dof_vy_energy = bed_1dof_sq_err

    return {
        "exact_q": exact,
        "multi_step_sorting": {
            "steps": 10,
            "dt": dt,
            "min_inter_payload_separation": round(min_sep, 10),
            "separation_positive": (min_sep > 4.0),
            "programmed_scrub": 0.0,
            "programmed_total_energy": round(total_prog_energy, 10),
        },
        "r5_matched_nulls": {
            "uniform_belt_min_sq_err": round(uniform_sq_err, 10),
            "uniform_belt_energy_matched_sq_err": round(uniform_em_sq_err, 10),
            "uniform_belt_fails": (uniform_sq_err > 10.0 and uniform_em_sq_err >= uniform_sq_err),
            "random_null_trials": n_trials,
            "random_null_mean_scrub": round(mean_null_scrub, 10),
            "random_null_mean_omega_err_ratio": round(mean_null_omega_err_ratio, 10),
            "random_null_max_energy_mismatch": max_energy_mismatch,
            "random_null_max_mean_vel_mismatch": max_mean_vel_mismatch,
            "aligned_1dof_sq_err": round(bed_1dof_sq_err, 10),
            "aligned_1dof_lateral_loss_fraction": 1.0 if bed_1dof_vy_energy > 0.0 else 0.0,
        },
    }


def run_all_benchmarks(oracle):
    return {
        "bench_r1": run_r1_benchmarks(oracle),
        "bench_r2": run_r2_benchmarks(oracle),
        "bench_r3": run_r3_benchmarks(oracle),
        "bench_r4": run_r4_benchmarks(oracle),
    }
