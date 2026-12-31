#!/usr/bin/env python3
"""Deterministic numerical benchmarks with exact rational witnesses."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import sys
from collections import deque

STUDY_DIR = pathlib.Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import f1_hypercar_oracle as oracle  # noqa: E402


def _q_to_float(rec: dict) -> float:
    return float(rec["num"]) / float(rec["den"])


def _canonical_json_bytes(obj: object) -> bytes:
    return (
        json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
        + "\n"
    ).encode("utf-8")


# --- Bench M1: TJI Multi-Jet Ignition Covering & Proof-DAG Search (+ F2 Freevalve) ---

def _build_proof_dag_adj(n_nodes: int, instance_id: int) -> list[list[int]]:
    """Build deterministic proof state-space graph with chain edges, shortcuts, and lemma barriers."""
    adj: list[list[int]] = [[] for _ in range(n_nodes)]
    # Place 8 deterministic barrier cuts (simulating dead-end proof gaps on a serial chain)
    barriers = set()
    state = (20261206 + instance_id * 1000003) & 0x7FFFFFFF
    for _ in range(8):
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        cut = 4 + (state % (n_nodes - 8))
        barriers.add(cut)
    for u in range(n_nodes - 1):
        if u not in barriers:
            adj[u].append(u + 1)
            adj[u + 1].append(u)
    # Local tactic lemma-jump edges within non-barrier neighborhoods
    for u in range(0, n_nodes - 2, 3):
        if (u not in barriers) and ((u + 1) not in barriers):
            adj[u].append(u + 2)
            adj[u + 2].append(u)
    return adj


def _bfs_reachable(adj: list[list[int]], seeds: list[int], max_steps: int) -> set[int]:
    dist: dict[int, int] = {}
    q: deque[int] = deque()
    for s in seeds:
        if s not in dist:
            dist[s] = 0
            q.append(s)
    while q:
        u = q.popleft()
        d = dist[u]
        if d >= max_steps:
            continue
        for v in adj[u]:
            if v not in dist:
                dist[v] = d + 1
                q.append(v)
    return set(dist.keys())


def run_bench_m1() -> dict:
    f1_exact = oracle.oracle_f1_tji_covering()
    f2_exact = oracle.oracle_f2_freevalve_pneumatic()

    # Proof-DAG reachability under strict knock/step deadline T_max = 10 across 100 deterministic instances
    n_nodes = 96
    n_instances = 100
    t_max = 10
    seed_sets = {
        "m1_center": [48],
        "m2_equi": [24, 72],
        "m4_equi": [12, 36, 60, 84],
        "m8_equi": [6, 18, 30, 42, 54, 66, 78, 90],
        "m8_clustered": [0, 1, 2, 3, 4, 5, 6, 7],
    }
    solved_counts = {k: 0 for k in seed_sets}
    mean_coverage_sum = {k: 0.0 for k in seed_sets}

    for inst in range(n_instances):
        adj = _build_proof_dag_adj(n_nodes, inst)
        target = (inst * 37 + 11) % n_nodes
        for name, seeds in seed_sets.items():
            reached = _bfs_reachable(adj, seeds, t_max)
            mean_coverage_sum[name] += float(len(reached)) / float(n_nodes)
            if target in reached:
                solved_counts[name] += 1

    dag_rates = {k: float(solved_counts[k]) / float(n_instances) for k in seed_sets}
    dag_cov = {k: mean_coverage_sum[k] / float(n_instances) for k in seed_sets}
    gain_m8_vs_m1 = dag_rates["m8_equi"] / dag_rates["m1_center"]
    gain_m8_vs_clustered = dag_rates["m8_equi"] / dag_rates["m8_clustered"]

    # Half-sine cam time-area integral (T=24, H=12) vs Freevalve bang-bang (288)
    t_steps = f2_exact["t_steps"]
    h_peak = f2_exact["h_peak"]
    half_sine_area = sum(
        float(h_peak) * math.sin(math.pi * (t + 0.5) / float(t_steps))
        for t in range(t_steps)
    )
    freevalve_vs_sine_ratio = float(f2_exact["bang_bang_area"]) / half_sine_area

    return {
        "exact_f1_tji": f1_exact,
        "exact_f2_freevalve": f2_exact,
        "proof_dag_ensemble": {
            "n_nodes": n_nodes,
            "n_instances": n_instances,
            "step_deadline_t_max": t_max,
            "solved_counts": solved_counts,
            "reachability_rates": dag_rates,
            "mean_graph_coverage": dag_cov,
            "gain_m8_vs_m1": gain_m8_vs_m1,
            "gain_m8_vs_clustered": gain_m8_vs_clustered,
        },
        "freevalve_vs_half_sine": {
            "bang_bang_area": float(f2_exact["bang_bang_area"]),
            "half_sine_area": half_sine_area,
            "ratio_bang_bang_to_sine": freevalve_vs_sine_ratio,
        },
    }


# --- Bench M2: F1 Hybrid Dual-Reservoir Co-State lambda* Water-Filling ---

def run_bench_m2() -> dict:
    f3_exact = oracle.oracle_f3_kkt_costate()
    sq = f3_exact["quantisation_32layer"]
    rep = f3_exact["lap_16seg"]
    return {
        "exact_f3_kkt_costate": f3_exact,
        "summary": {
            "quantisation_distortion_reduction": _q_to_float(sq["distortion_reduction_ratio"]),
            "quantisation_inverted_penalty": _q_to_float(sq["inverted_penalty_ratio"]),
            "lap_utility_gain": _q_to_float(rep["gain_ratio"]),
            "total_improving_swaps": int(sq["improving_swaps"]) + int(rep["improving_swaps"]),
            "homogeneous_null_exact_zero_gain": bool(f3_exact["homogeneous_null"]["exact_zero_gain"]),
            "harvest_deadband_zero": bool(f3_exact["harvest_deploy_eta_4_5"]["deadband_blocks_arbitrage"]),
        },
    }


# --- Bench M3: Malcolm Smith Inerter (J-Damper) Relative-Acceleration Coupling ---

def _rk4_integrate(deriv_fn, y0: list[float], dt: float, n_steps: int) -> tuple[list[float], list[list[float]]]:
    y = list(y0)
    ts = [0.0]
    ys = [list(y)]
    dim = len(y)
    for step in range(n_steps):
        t = step * dt
        k1 = deriv_fn(t, y)
        y2 = [y[i] + 0.5 * dt * k1[i] for i in range(dim)]
        k2 = deriv_fn(t + 0.5 * dt, y2)
        y3 = [y[i] + 0.5 * dt * k2[i] for i in range(dim)]
        k3 = deriv_fn(t + 0.5 * dt, y3)
        y4 = [y[i] + dt * k3[i] for i in range(dim)]
        k4 = deriv_fn(t + dt, y4)
        y = [y[i] + (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]) for i in range(dim)]
        ts.append((step + 1) * dt)
        ys.append(list(y))
    return ts, ys


def _settling_time_5pct(ts: list[float], sig: list[float]) -> float:
    peak = max(abs(v) for v in sig)
    if peak <= 0.0:
        return 0.0
    thresh = 0.05 * peak
    last_exceed = 0.0
    for t, v in zip(ts, sig):
        if abs(v) > thresh:
            last_exceed = t
    return last_exceed


def run_bench_m3() -> dict:
    f4_exact = oracle.oracle_f4_smith_inerter()

    # Coupled 2-DOF system: m1=m2=1, k0=1, kc=4 => omega_rel = sqrt(1 + 2*4) = 3.0, c0=0.12
    k0 = 1.0
    kc = 4.0
    c0 = 0.12
    omega_r = math.sqrt(k0 + 2.0 * kc)  # 3.0

    # Optimal Den Hartog / Smith Tuned Inerter-Damper (TID) across terminals (1, 2):
    # mass ratio mu = 2*b = 0.25 -> b = 0.125
    mu = 0.25
    b_tid = 0.5 * mu
    omega_t = omega_r / (1.0 + mu)  # 2.4
    zeta_t = math.sqrt(3.0 * mu / (8.0 * (1.0 + mu)))
    k_t = 0.5 * mu * omega_t * omega_t  # 0.72
    c_t = zeta_t * mu * omega_t

    # Undamped pure inerter control: b_undamped = 0.5, c_t = 0
    b_undamped = 0.5

    # Exact H_inf frequency-response sweep over omega in [0.05, 6.0]
    n_freq = 1200
    peak_base = 0.0
    w_peak_base = 0.0
    peak_tid = 0.0
    w_peak_tid = 0.0
    peak_undamped = 0.0
    w_peak_undamped = 0.0

    for idx in range(1, n_freq + 1):
        w = 6.0 * float(idx) / float(n_freq)
        # Baseline: 1 / ((9 - w^2) + i*c0*w)
        d_base = complex(9.0 - w * w, c0 * w)
        mag_base = 1.0 / abs(d_base)
        if mag_base > peak_base:
            peak_base = mag_base
            w_peak_base = w

        # Floating TID: Z_tid(iw) = -2*b*w^2*(k_t + i*w*c_t) / ((k_t - b*w^2) + i*w*c_t)
        num_tid = complex(k_t, w * c_t) * (-2.0 * b_tid * w * w)
        den_tid = complex(k_t - b_tid * w * w, w * c_t)
        d_tid = d_base + (num_tid / den_tid)
        mag_tid = 1.0 / abs(d_tid)
        if mag_tid > peak_tid:
            peak_tid = mag_tid
            w_peak_tid = w

        # Undamped pure inerter: 1 / ((9 - (1 + 2*b_undamped)*w^2) + i*c0*w)
        d_und = complex(9.0 - (1.0 + 2.0 * b_undamped) * w * w, c0 * w)
        mag_und = 1.0 / abs(d_und)
        if mag_und > peak_undamped:
            peak_undamped = mag_und
            w_peak_undamped = w

    # Time-domain relative-mode impulse response (r(0)=0, rdot(0)=1, dt=0.005, T=60.0 -> 12000 steps)
    dt = 0.005
    n_steps = 12000

    def deriv_rel_base(_t: float, y: list[float]) -> list[float]:
        r, rd = y
        return [rd, -c0 * rd - 9.0 * r]

    def deriv_rel_tid(_t: float, y: list[float]) -> list[float]:
        r, rd, z, zd = y
        f12 = k_t * (r - z) + c_t * (rd - zd)
        rdd = -c0 * rd - 9.0 * r - 2.0 * f12
        zdd = f12 / b_tid
        return [rd, rdd, zd, zdd]

    ts_b, ys_b = _rk4_integrate(deriv_rel_base, [0.0, 1.0], dt, n_steps)
    ts_t, ys_t = _rk4_integrate(deriv_rel_tid, [0.0, 1.0, 0.0, 0.0], dt, n_steps)
    ts5_base = _settling_time_5pct(ts_b, [row[0] for row in ys_b])
    ts5_tid = _settling_time_5pct(ts_t, [row[0] for row in ys_t])

    # Common-mode forcing test (f1(t) = f2(t) = cos(1.3*t), T=20.0 -> 4000 steps)
    n_cm = 4000

    def cm_force(t: float) -> float:
        return math.cos(1.3 * t)

    def deriv_2dof_base(t: float, y: list[float]) -> list[float]:
        x1, v1, x2, v2 = y
        f = cm_force(t)
        a1 = f - c0 * v1 - k0 * x1 - kc * (x1 - x2)
        a2 = f - c0 * v2 - k0 * x2 + kc * (x1 - x2)
        return [v1, a1, v2, a2]

    def deriv_2dof_tid(t: float, y: list[float]) -> list[float]:
        # State: x1, v1, x2, v2, y_int, vy_int (floating TID between node 1 and node 2)
        x1, v1, x2, v2, yi, vyi = y
        f = cm_force(t)
        f12 = k_t * (x1 - yi) + c_t * (v1 - vyi)
        a1 = f - c0 * v1 - k0 * x1 - kc * (x1 - x2) - f12
        a2 = f - c0 * v2 - k0 * x2 + kc * (x1 - x2) + f12
        # Floating inerter equation: b_tid * (ayi - a2) = f12 => ayi = a2 + f12 / b_tid
        ayi = a2 + f12 / b_tid
        return [v1, a1, v2, a2, vyi, ayi]

    def deriv_2dof_grounded(t: float, y: list[float]) -> list[float]:
        # Grounded mass m_g = 0.5 added to node 1 => m1 = 1.5, m2 = 1.0
        x1, v1, x2, v2 = y
        f = cm_force(t)
        a1 = (f - c0 * v1 - k0 * x1 - kc * (x1 - x2)) / 1.5
        a2 = f - c0 * v2 - k0 * x2 + kc * (x1 - x2)
        return [v1, a1, v2, a2]

    _, y_cm_base = _rk4_integrate(deriv_2dof_base, [0.0, 0.0, 0.0, 0.0], dt, n_cm)
    _, y_cm_tid = _rk4_integrate(deriv_2dof_tid, [0.0, 0.0, 0.0, 0.0, 0.0, 0.0], dt, n_cm)
    _, y_cm_gr = _rk4_integrate(deriv_2dof_grounded, [0.0, 0.0, 0.0, 0.0], dt, n_cm)

    max_tid_cm_drift = max(
        abs((y_cm_tid[i][0] + y_cm_tid[i][2]) - (y_cm_base[i][0] + y_cm_base[i][2]))
        for i in range(len(y_cm_base))
    )
    max_gr_cm_drift = max(
        abs((y_cm_gr[i][0] + y_cm_gr[i][2]) - (y_cm_base[i][0] + y_cm_base[i][2]))
        for i in range(len(y_cm_base))
    )

    return {
        "exact_f4_smith_inerter": f4_exact,
        "frequency_response": {
            "omega_r_analytical": omega_r,
            "baseline_peak": peak_base,
            "baseline_peak_omega": w_peak_base,
            "tid_peak": peak_tid,
            "tid_peak_omega": w_peak_tid,
            "tid_peak_reduction_ratio": peak_base / peak_tid,
            "undamped_inerter_peak": peak_undamped,
            "undamped_inerter_omega": w_peak_undamped,
            "undamped_freq_lowered": w_peak_undamped < w_peak_base,
            "undamped_fails_peak_reduction": peak_undamped >= peak_base,
        },
        "time_domain": {
            "baseline_settling_time_5pct": ts5_base,
            "tid_settling_time_5pct": ts5_tid,
            "tid_settling_reduction_ratio": ts5_base / ts5_tid,
            "tid_max_common_mode_drift": max_tid_cm_drift,
            "grounded_mass_max_common_mode_drift": max_gr_cm_drift,
        },
    }


# --- Bench M4: Kamm Friction-Circle TV + Venturi Porpoising ODE + Helmholtz + Axial-Flux ---

def _simulate_venturi_ode(
    gain_g: float,
    damping_c: float,
    floor_clamp_h: float | None = None,
    dt: float = 0.005,
    n_steps: int = 12000,
) -> dict:
    """Simulate 2nd-order Venturi ride-height ODE with aerodynamic stall-reattach hysteresis."""
    k_susp = 9.0
    h_nom = 1.0
    h_stall = 0.40
    h_reattach = 0.65
    eps = 0.35

    h = 1.0
    v = 0.0
    stalled = False
    tail_start = int(0.65 * n_steps)
    tail_vals: list[float] = []
    stall_events = 0

    def accel(h_val: float, v_val: float, is_stalled: bool) -> float:
        f_aero = 0.0 if is_stalled else gain_g / ((h_val + eps) * (h_val + eps))
        return -damping_c * v_val - k_susp * (h_val - h_nom) - f_aero

    for step in range(n_steps):
        # RK4 step holding aerodynamic stall state over sub-step, then update hysteresis latch
        k1_h = v
        k1_v = accel(h, v, stalled)

        h2 = h + 0.5 * dt * k1_h
        v2 = v + 0.5 * dt * k1_v
        k2_h = v2
        k2_v = accel(h2, v2, stalled)

        h3 = h + 0.5 * dt * k2_h
        v3 = v + 0.5 * dt * k2_v
        k3_h = v3
        k3_v = accel(h3, v3, stalled)

        h4 = h + dt * k3_h
        v4 = v + dt * k3_v
        k4_h = v4
        k4_v = accel(h4, v4, stalled)

        h = h + (dt / 6.0) * (k1_h + 2.0 * k2_h + 2.0 * k3_h + k4_h)
        v = v + (dt / 6.0) * (k1_v + 2.0 * k2_v + 2.0 * k3_v + k4_v)

        if floor_clamp_h is not None and h < floor_clamp_h:
            h = floor_clamp_h
            if v < 0.0:
                v = 0.0

        if (not stalled) and h <= h_stall:
            stalled = True
            stall_events += 1
        elif stalled and h >= h_reattach:
            stalled = False

        if step >= tail_start:
            tail_vals.append(h)

    tail_amp = max(tail_vals) - min(tail_vals)
    return {
        "gain_g": gain_g,
        "damping_c": damping_c,
        "floor_clamp_h": floor_clamp_h,
        "final_h": h,
        "tail_amp": tail_amp,
        "stall_events": stall_events,
    }


def run_bench_m4() -> dict:
    f5_exact = oracle.oracle_f5_kamm_torque_vectoring()
    f6_exact = oracle.oracle_f6_venturi_helmholtz_axial()

    # Continuous Venturi ODE across 4 regimes (subcritical saddle-node boundary G_sn = 3.2805):
    # 1. Low aero gain (G=0.80, c=0.6): stable attached equilibrium
    # 2. High aero gain, low damping (G=3.20, c=0.6): sustained stall-reattach porpoising limit cycle
    # 3. High aero gain, active damping cure (G=3.20, c=4.5): damped attached convergence
    # 4. High aero gain, floor-clamp bump-stop cure (G=3.20, c=0.6, clamp=0.45 > h_stall=0.40): stable
    ode_low_g = _simulate_venturi_ode(gain_g=0.80, damping_c=0.6, floor_clamp_h=None)
    ode_porpoise = _simulate_venturi_ode(gain_g=3.20, damping_c=0.6, floor_clamp_h=None)
    ode_damped_cure = _simulate_venturi_ode(gain_g=3.20, damping_c=4.5, floor_clamp_h=None)
    ode_clamp_cure = _simulate_venturi_ode(gain_g=3.20, damping_c=0.6, floor_clamp_h=0.45)
    ode_supercrit_damping_only = _simulate_venturi_ode(gain_g=3.50, damping_c=4.5, floor_clamp_h=None)
    ode_supercrit_clamp = _simulate_venturi_ode(gain_g=3.50, damping_c=0.6, floor_clamp_h=0.45)

    return {
        "exact_f5_kamm_tv": f5_exact,
        "exact_f6_venturi_helmholtz_axial": f6_exact,
        "venturi_continuous_ode": {
            "low_gain_stable": ode_low_g,
            "high_gain_porpoising": ode_porpoise,
            "active_damping_cure": ode_damped_cure,
            "floor_clamp_cure": ode_clamp_cure,
            "supercritical_damping_only_obstruction": ode_supercrit_damping_only,
            "supercritical_floor_clamp_cure": ode_supercrit_clamp,
        },
    }


def run_all_benchmarks() -> dict:
    m1 = run_bench_m1()
    m2 = run_bench_m2()
    m3 = run_bench_m3()
    m4 = run_bench_m4()
    payload = {
        "schema": "f1_hypercar_metrics.v1",
        "m1_tji_and_freevalve": m1,
        "m2_kkt_costate": m2,
        "m3_smith_inerter": m3,
        "m4_kamm_venturi_helmholtz_axial": m4,
    }
    raw_bytes = _canonical_json_bytes(payload)
    payload_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    return {
        **payload,
        "metrics_payload_sha256": payload_sha256,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run deterministic CPU benchmarks M1-M4 for F1 and hypercar operators.")
    parser.add_argument("--out", type=str, default=str(STUDY_DIR / "certificate.json"), help="Output metrics JSON path")
    args = parser.parse_args()
    data = run_all_benchmarks()
    out_path = pathlib.Path(args.out)
    out_path.write_bytes(_canonical_json_bytes(data))
    print(f"Wrote {out_path.name} (metrics_payload_sha256={data['metrics_payload_sha256'][:16]}...)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
