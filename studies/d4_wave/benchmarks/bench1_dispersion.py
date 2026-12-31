"""Benchmark 1: angular dispersion, and the cost of 1 degree over 20 wavelengths.

    python bench1_dispersion.py table    exact roots of the discrete dispersion relations
    python bench1_dispersion.py time     measured phase and run time, time domain
    python bench1_dispersion.py freq     measured phase, time and memory, direct solver

Phase is measured from a point source against the exact 2-D Green's function
H0(kr), as the error accumulated between r = 3 and r = 23 wavelengths.
"""
import json
import os
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
import numpy as np                                                  # noqa: E402
from optifab_d4_wave import helmholtz as hz, stencils as st, td_wave as td   # noqa: E402

SAFETY = 0.98                       # c dt/h as a fraction of each scheme's own limit
PPWS = (6, 8, 10, 12, 16, 20, 24, 32)
NEAR, FAR = 3.0, 23.0
ANGLES = np.arange(0, 46, 5)


def save(name, data):
    with open(os.path.join(ROOT, "results", name), "w") as f:
        json.dump(data, f, indent=1)


def cross4_wavenumber(ppw, theta):
    """Standard fourth-order five-point-per-axis cross stencil, for context only."""
    from scipy.optimize import brentq
    kh = 2 * np.pi / ppw

    def f(k):
        X, Y = (4 * np.sin(k * t / 2) ** 2 for t in (np.cos(theta), np.sin(theta)))
        return X + X * X / 12 + Y + Y * Y / 12 - kh * kh
    return brentq(f, 0.5 * kh, 1.6 * kh, xtol=1e-15, rtol=1e-14)


def table():
    from scipy.optimize import brentq
    courant = {s: SAFETY ** 2 * td.COURANT2_LIMIT[s] for s in st.TIME_SCHEMES}
    thetas = np.radians(ANGLES)
    out = dict(safety=SAFETY, rows=[], required=[])
    for domain, schemes in (("frequency", st.HELMHOLTZ_SCHEMES), ("time", st.TIME_SCHEMES)):
        for s in schemes:
            c2 = courant[s] if domain == "time" else None
            for p in PPWS:
                e = np.array([st.phase_velocity_error(s, p, t, c2) for t in thetas])
                out["rows"].append(dict(domain=domain, scheme=s, ppw=p, error=e.tolist(),
                                        anisotropy=float(e.max() - e.min()),
                                        phase20=st.worst_phase_error_deg(s, p, 20.0, c2)))
            out["required"].append(dict(domain=domain, scheme=s, **{
                "ppw_%ddeg" % d: st.required_ppw(s, d, 20.0, c2) for d in (1, 10)}))

    def worst(p):
        kh = 2 * np.pi / p
        return 7200 * max(abs(cross4_wavenumber(p, t) / kh - 1) for t in thetas)
    out["required"].append(dict(domain="frequency", scheme="4th-order cross (context)", **{
        "ppw_%ddeg" % d: brentq(lambda p: worst(p) - d, 5, 100) for d in (1, 10)}))
    save("bench1_table.json", out)
    for r in out["required"]:
        print("%-10s %-26s 1deg: %7.2f PPW   10deg: %6.2f PPW" % (
            r["domain"], r["scheme"], r["ppw_1deg"], r["ppw_10deg"]))


def geometry(ppw):
    # 3.5 wavelengths beside the source: probes near 0 degrees run parallel to the
    # layer, where any PML reflects more.
    npml = int(round(2.0 * ppw))
    src = npml + int(round(3.5 * ppw))
    n = src + int(np.ceil((FAR + 0.6) * ppw)) + npml
    probes = []
    for a in np.radians(ANGLES):
        for r in (NEAR, FAR):
            probes.append((int(round(r * ppw * np.cos(a))), int(round(r * ppw * np.sin(a)))))
    return n, npml, src, probes


def phase_errors(values, probes, ppw):
    """Accumulated phase error (degrees) between the near and far probe of each angle."""
    from scipy.special import hankel1
    r = np.hypot(*np.array(probes, float).T) / ppw
    rel = np.asarray(values) / hankel1(0, 2 * np.pi * r)
    return np.degrees(np.angle(rel[1::2] / rel[0::2]))


def time_case(scheme, ppw, repeats=2):
    h = 1.0 / ppw
    dt = td.courant_dt(scheme, h, 1.0, SAFETY)
    n, npml, src, probes = geometry(ppw)
    steps = td.steps_for(FAR + 11.0, dt)
    t = np.arange(steps) * dt
    pulse = (np.sin(2 * np.pi * (t - 4)) * np.exp(-((t - 4) / 1.5) ** 2))[:, None]
    nodes = [(src + a, src + b) for a, b in probes]
    wall = []
    for _ in range(repeats):
        w = td.WaveSolver(np.ones((n, n)), h, dt, scheme, npml)
        t0 = time.process_time()
        trace, _ = w.run(steps, [(src, src)], pulse, nodes)
        wall.append(time.process_time() - t0)
    tn = (np.arange(steps) + 1) * dt
    spectrum = (np.exp(2j * np.pi * tn)[:, None] * trace).sum(0)
    e = phase_errors(spectrum, probes, ppw)
    return dict(scheme=scheme, ppw=ppw, n=n, steps=steps, seconds=min(wall),
                megabytes=sum(a.nbytes for a in (w.u, w.v, w.s, w.px, w.py, w.qy)) / 1e6,
                phase=e.tolist(), worst=float(np.abs(e).max()))


def time_domain():
    td.kernel()
    rows = []
    for scheme, ppws in (("9pt-D4-LW", (6, 8, 10, 12, 16, 20)), ("9pt-D4", (10, 20, 40, 57)),
                         ("5pt", (10, 20, 40, 79))):
        for p in ppws:
            rows.append(time_case(scheme, p, 2 if p > 40 else 3))
            print("%-10s ppw %3d n %5d steps %5d  worst %8.3f deg  %8.3f s  %7.1f MB" % tuple(
                rows[-1][k] for k in ("scheme", "ppw", "n", "steps", "worst", "seconds", "megabytes")), flush=True)
    save("bench1_time.json", rows)


def freq_case(scheme, ppw):
    n, npml, src, probes = geometry(ppw)
    J = np.zeros((n, n))
    J[src, src] = ppw ** 2
    s = hz.HelmholtzSolver((n, n), 1.0 / ppw, 2 * np.pi, npml, scheme)
    eps, b = np.ones((n, n)), s.rhs(J)
    t0 = time.process_time()
    s.factorize(eps)
    t1 = time.process_time()
    E = s.solve(b).reshape(n, n)
    t2 = time.process_time()
    e = phase_errors([E[src + a, src + c] for a, c in probes], probes, ppw)
    # SuperLU stores complex values (16 bytes) with 4-byte row indices.
    return dict(scheme=scheme, ppw=ppw, n=n, factor_seconds=t1 - t0, solve_seconds=t2 - t1,
                factor_nnz=s.factor_nnz, gigabytes=s.factor_nnz * 20 / 1e9,
                phase=e.tolist(), worst=float(np.abs(e).max()))


def frequency_domain():
    rows = []
    for scheme, ppws in (("9pt-D4-Helmholtz", (8, 10, 13, 20)), ("9pt-D4-M", (8, 13)),
                         ("9pt-D4", (13,)), ("5pt-tuned", (13, 18, 26)),
                         ("5pt", (13, 18, 26, 35))):
        for p in ppws:
            rows.append(freq_case(scheme, p))
            print("%-17s ppw %3d n %5d  worst %8.3f deg  factor %7.2f s  solve %6.2f s  LU %6.3f GB" % tuple(
                rows[-1][k] for k in ("scheme", "ppw", "n", "worst", "factor_seconds", "solve_seconds",
                                      "gigabytes")), flush=True)
    save("bench1_freq.json", rows)


if __name__ == "__main__":
    {"table": table, "time": time_domain, "freq": frequency_domain}[sys.argv[1]]()
