"""Benchmark 3: ultrasound focusing through layered soft tissue.

    python bench3_ultrasound.py phases smooth|sharp axial|steered   element phases, all grids
    python bench3_ultrasound.py judge I N    fire planned delays in the reference solver
    python bench3_ultrasound.py predict I N  same delays, focus as predicted by each solver
    python bench3_ultrasound.py envelope     carrier-demodulated propagator, cost and accuracy
    python bench3_ultrasound.py collect

Delays are planned by time reversal in a coarse simulation, then judged by a
separate simulation on a much finer grid.
"""
import json
import os
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
import numpy as np                                                  # noqa: E402
from optifab_d4_wave import td_wave as td, ultrasound as us   # noqa: E402

OUT = os.path.join(ROOT, "results")
SHARDS = os.environ.get("D4_WAVE_SHARDS", OUT)
REF_PPW, JUDGE_PPW = 32, 24
GRID = {"5pt": (6, 8, 10, 12, 16, 20, 24, 32, 40), "9pt-D4": (6, 8, 10, 12, 16, 20, 24, 32),
        "9pt-D4-LW": (6, 8, 10, 12, 16, 20, 24)}
EDGES = dict(smooth=0.4, sharp=0.0)       # interface half-width, mm
PLANS = [(s, p) for s in GRID for p in (6, 8, 12)]


def save(name, data, folder=OUT):
    with open(os.path.join(folder, name), "w") as f:
        json.dump(data, f, indent=1)


def load(name):
    with open(os.path.join(SHARDS, name)) as f:
        return json.load(f)


def phases(tag, target):
    td.kernel()
    edge = EDGES[tag]
    ref = us.Scene(REF_PPW, "9pt-D4-LW", edge).element_phases(target)
    out = dict(edge=edge, reference={target: ref.tolist()}, rows=[])
    for scheme, ppws in GRID.items():
        for p in ppws:
            scene = us.Scene(p, scheme, edge)
            t0 = time.process_time()
            ph = scene.element_phases(target)
            sec = time.process_time() - t0
            d = ph - ref
            d -= 2 * np.pi * np.round(d[31] / (2 * np.pi))
            out["rows"].append(dict(
                scheme=scheme, ppw=p, target=target, seconds=sec, cells=int(scene.c.size),
                phases=ph.tolist(), mean_deg=float(np.degrees(d.mean())),
                differential_rms_deg=float(np.degrees(d.std()))))
            r = out["rows"][-1]
            print("%-10s %3d %-8s mean %9.2f deg  differential rms %7.3f deg  %6.2f s" % (
                scheme, p, target, r["mean_deg"], r["differential_rms_deg"], sec), flush=True)
    save("_b3_phases_%s_%s.json" % (tag, target), out, SHARDS)


def load_phases(tag):
    parts = [load("_b3_phases_%s_%s.json" % (tag, t)) for t in us.TARGETS]
    return dict(edge=EDGES[tag], rows=sum((p["rows"] for p in parts), []),
                reference={t: p["reference"][t] for t, p in zip(us.TARGETS, parts)})


def judge(i, n):
    data = load_phases("smooth")
    table = {(r["scheme"], r["ppw"], r["target"]): r["phases"] for r in data["rows"]}
    jobs = []
    for target in us.TARGETS:
        jobs.append(("reference plan", 0, target, us.delays_from_phases(np.array(data["reference"][target]))))
        jobs.append(("no correction", 0, target, us.geometric_delays(target)))
        jobs += [(s, p, target, us.delays_from_phases(np.array(table[s, p, target]))) for s, p in PLANS]
    rows = []
    for scheme, ppw, target, delays in jobs[i::n]:
        scene = us.Scene(JUDGE_PPW, "9pt-D4-LW")
        m = us.focus_metrics(*scene.transmit(delays, target), target)
        rows.append(dict(plan=scheme, ppw=ppw, target=target, **m))
        print(scheme, ppw, target, {k: round(v, 3) for k, v in m.items()}, flush=True)
    save("_b3_judge_%d.json" % i, rows, SHARDS)


def predict(i, n):
    """Same delays (reference plan), different solvers: where does each put the focus?"""
    data = load_phases("smooth")
    jobs = [(s, p, t) for t in us.TARGETS for s in GRID for p in (6, 8, 12)]
    jobs += [("9pt-D4-LW", REF_PPW, t) for t in us.TARGETS]
    rows = []
    for scheme, ppw, target in jobs[i::n]:
        delays = us.delays_from_phases(np.array(data["reference"][target]))
        m = us.focus_metrics(*us.Scene(ppw, scheme).transmit(delays, target), target)
        rows.append(dict(solver=scheme, ppw=ppw, target=target, **m))
    save("_b3_predict_%d.json" % i, rows, SHARDS)


def envelope():
    """CW field of a point source: explicit carrier stepping, implicit envelope, direct solve."""
    ppw, L, sponge = 12, 14, 24
    n = L * ppw + 1
    w0, h, c = 2 * np.pi, 1.0 / ppw, np.ones((n, n))
    src = (n // 2, n // 2)
    S = np.zeros((n, n))
    S[src] = ppw ** 2
    a = np.arange(n) - n // 2
    R = np.hypot(*np.meshgrid(a, a, indexing="ij")) * h
    inside = (R > 1) & (R < 4.5)
    rows = []

    def record(method, step, seconds, field, ref):
        e = float(np.linalg.norm((field - ref)[inside]) / np.linalg.norm(ref[inside]))
        rows.append(dict(method=method, step_periods=step, seconds=seconds, error=e))
        print("%-34s T=%5.3f periods  %7.3f s  difference %.2e" % (method, step, seconds, e), flush=True)

    ramp = np.sin(np.linspace(0, np.pi / 2, 9)) ** 2
    t0 = time.process_time()
    steady = td.ImplicitEnvelope(c, h, w0, 1.0, sponge=sponge).steady_state(S)
    record("direct frequency-domain solve", 0.0, time.process_time() - t0, steady, steady)
    total = 24.0
    for T in (0.25, 0.5, 1.0, 2.0):
        t0 = time.process_time()
        env = td.ImplicitEnvelope(c, h, w0, T, sponge=sponge)
        steps = int(round(total / T))
        for m in range(steps):
            g = np.interp(m * T, np.linspace(0, 4, 9), ramp)
            p = env.step(g * S)
        record("implicit envelope", T, time.process_time() - t0, p, steady)
    env = td.ImplicitEnvelope(c, h, w0, 0.5, sponge=sponge, drift=False)
    for m in range(48):
        p = env.step(np.interp(m * 0.5, np.linspace(0, 4, 9), ramp) * S)
    record("implicit envelope, drift deleted", 0.5, 0.0, p, steady)

    # Explicit carrier stepping, amplitude read off by a one-period projection.
    from scipy.special import hankel1
    exact = np.where(R > 0, 0.25j * hankel1(0, w0 * np.maximum(R, h)), 0)
    for scheme in ("9pt-D4", "9pt-D4-LW"):
        dt0 = td.courant_dt(scheme, h, 1.0, 0.98)
        per = int(np.ceil(1.0 / dt0))
        dt = 1.0 / per
        nst = int(total) * per
        t = np.arange(nst) * dt
        sig = (np.interp(t, np.linspace(0, 4, 9), ramp) * np.cos(w0 * t))[:, None]
        rec = [(i, j) for i, j in np.argwhere(inside)]
        t0 = time.process_time()
        w = td.WaveSolver(c, h, dt, scheme, sponge)
        w.run(nst - per, [src], sig[:-per])
        tr, _ = w.run(per, [src], sig[-per:], rec)
        tn = (np.arange(nst - per, nst) + 1) * dt
        field = np.zeros((n, n), complex)
        field[inside] = 2.0 / per * (np.exp(1j * w0 * tn)[:, None] * tr).sum(0)
        record("explicit carrier " + scheme + " (vs exact)", dt, time.process_time() - t0, field, exact)
    record("envelope fixed point (vs exact)", 0.0, 0.0, steady, exact)
    save("bench3_envelope.json", rows)


def collect():
    import glob
    out = {}
    for key, method, cases in (
            ("judge", "plan", [("reference plan", 0), ("no correction", 0)] + PLANS),
            ("predict", "solver", PLANS + [("9pt-D4-LW", REF_PPW)])):
        rows = []
        for f in sorted(glob.glob(os.path.join(SHARDS, "_b3_%s_*.json" % key))):
            with open(f) as g:
                rows += json.load(g)
        expected = [(s, p, t) for t in us.TARGETS for s, p in cases]
        by_case = {(r[method], r["ppw"], r["target"]): r for r in rows}
        if len(rows) != len(expected) or set(by_case) != set(expected):
            raise SystemExit("missing, duplicate or unexpected %s results" % key)
        out[key] = [by_case[case] for case in expected]
    out["smooth"], out["sharp"] = load_phases("smooth"), load_phases("sharp")
    save("bench3.json", out)


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "phases":
        phases(sys.argv[2], sys.argv[3])
    elif cmd in ("judge", "predict"):
        globals()[cmd](int(sys.argv[2]), int(sys.argv[3]))
    else:
        globals()[cmd]()
