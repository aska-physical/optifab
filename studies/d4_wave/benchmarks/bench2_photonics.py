"""Benchmark 2: adjoint design on a coarse grid, judged on a 4x finer grid.

    python bench2_photonics.py design I N     run shard I of N, write results/_b2_I.npz
    python bench2_photonics.py collect        merge shards into bench2.json + designs.npz
    python bench2_photonics.py study I N      after collect: fixed-design convergence,
                                              reference-grid error, spectral shift
    python bench2_photonics.py collect_study
    python bench2_photonics.py timing         cost of one design evaluation, run alone

Every arm gets the same optimiser, starting density, budget and footprint.  The
judge is a separate, finer grid solved with two different discretisations.
"""
import glob
import itertools
import json
import os
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
import numpy as np                                                  # noqa: E402
from optifab_d4_wave import photonics as ph                         # noqa: E402
from optifab_d4_wave.stencils import HELMHOLTZ_SCHEMES              # noqa: E402

OUT = os.path.join(ROOT, "results")
SHARDS = os.environ.get("D4_WAVE_SHARDS", OUT)
SEEDS, PPWS, REFINE = range(8), (10, 12), 4
JUDGES = ("5pt", "9pt-D4-M")


def jobs():
    return list(itertools.product(PPWS, SEEDS, ph.DEVICES, HELMHOLTZ_SCHEMES))


def run_shard(i, n):
    rows, designs, cache = [], {}, {}

    def ref(ppw, scheme, refine):
        key = (ppw, scheme, refine)
        if key not in cache:
            cache[key] = ph.reference_power(ppw, scheme, refine)
        return cache[key]

    def T(name, ppw, scheme, refine, rho):
        dev = ph.Device(name, ppw, scheme, refine)
        a = dev.amplitudes(rho)
        return (np.abs(a) ** 2 / ref(ppw, scheme, refine)).tolist(), np.angle(a[0], deg=True)

    for ppw, seed, name, scheme in jobs()[i::n]:
        t0 = time.time()
        rho, hist = ph.design(name, ppw, scheme, seed)
        seconds = time.time() - t0
        binary = (rho > 0.5).astype(float)
        row = dict(device=name, ppw=ppw, scheme=scheme, seed=seed, design_seconds=seconds,
                   history=[round(float(v), 6) for v in hist],
                   grey=float(np.mean(4 * rho * (1 - rho))))
        row["coarse"], row["coarse_phase"] = T(name, ppw, scheme, 1, rho)
        row["coarse_binary"], _ = T(name, ppw, scheme, 1, binary)
        row["fine"], row["fine_phase"] = T(name, ppw, JUDGES[1], REFINE, rho)
        row["fine_binary"], _ = T(name, ppw, JUDGES[1], REFINE, binary)
        if seed < 4:
            row["fine_5pt"], _ = T(name, ppw, JUDGES[0], REFINE, rho)
        rows.append(row)
        designs["%s_%d_%s_%d" % (name, ppw, scheme, seed)] = np.rint(255 * rho).astype(np.uint8)
        print("%d/%d %s ppw%d %s seed%d  coarse %.4f  fine %.4f  binary %.4f  %.0fs" % (
            i, n, name, ppw, scheme, seed, sum(row["coarse"]), sum(row["fine"]),
            sum(row["fine_binary"]), time.time() - t0), flush=True)
        np.savez_compressed(os.path.join(SHARDS, "_b2_%d.npz" % i), rows=json.dumps(rows), **designs)


def collect():
    rows, designs = [], {}
    for f in sorted(glob.glob(os.path.join(SHARDS, "_b2_*.npz"))):
        with np.load(f) as z:
            rows += json.loads(str(z["rows"]))
            designs.update({k: z[k] for k in z.files if k != "rows"})
    expected = jobs()
    by_job = {(r["ppw"], r["seed"], r["device"], r["scheme"]): r for r in rows}
    keys = {"%s_%d_%s_%d" % (name, ppw, scheme, seed) for ppw, seed, name, scheme in expected}
    if len(rows) != len(expected) or set(by_job) != set(expected) or set(designs) != keys:
        raise SystemExit("missing, duplicate or unexpected design results")
    rows = [by_job[job] for job in expected]
    with open(os.path.join(OUT, "bench2.json"), "w") as f:
        json.dump(rows, f, indent=0)
    np.savez_compressed(os.path.join(OUT, "designs.npz"), **dict(sorted(designs.items())))
    print("merged", len(rows))


def load_design(name, ppw, scheme, seed):
    with np.load(os.path.join(OUT, "designs.npz")) as z:
        return z["%s_%d_%s_%d" % (name, ppw, scheme, seed)] / 255.0


def slab_index_error(ppw, scheme):
    """Relative error of the guided-mode index, from the phase advance along a guide."""
    d = ph.Device("straight", ppw, scheme)
    d.amplitudes(None)
    m, c = d.npml + 3 * d.cpu, d.nc // 2
    band = slice(c - (d.cpu // 2 if d.cpu % 2 == 0 else 0), c + max(d.cpu // 2, 1))
    phase = np.unwrap(np.angle(d.E[m:-m, band].sum(1)))
    return float(np.polyfit(np.arange(phase.size) * d.h, phase, 1)[0] / ph.slab_mode()[0] - 1)


def study_jobs():
    """Fixed in advance: seed-0 nine-point designs for convergence; the seed whose
    five-point splitter lost most, and its nine-point twin, for the spectrum."""
    out = [("converge", n, s, r) for n in ph.DEVICES for r in (4, 3, 2, 1) for s in HELMHOLTZ_SCHEMES]
    out = [("converge", n, "9pt-D4-M", r) for n in ph.DEVICES for r in (8, 6)] + out
    out += [("spectrum", s, float(w), 0) for s in ("5pt", "9pt-D4-Helmholtz")
            for w in np.round(np.arange(1.500, 1.5801, 0.008), 3)]
    return out


def study(i, n):
    with open(os.path.join(OUT, "bench2.json")) as f:
        rows = json.load(f)
    worst = min((r for r in rows if r["device"] == "splitter" and r["scheme"] == "5pt" and r["ppw"] == 10),
                key=lambda r: sum(r["fine"]))["seed"]
    out = []
    for kind, a, b, c in study_jobs()[i::n]:
        if kind == "converge":
            dev = ph.Device(a, 12, b, c)
            amp = dev.amplitudes(load_design(a, 12, "9pt-D4-Helmholtz", 0))
            out.append(dict(kind=kind, device=a, scheme=b, refine=c, phase=float(np.angle(amp[0], deg=True)),
                            T=float((np.abs(amp) ** 2).sum() / ph.reference_power(12, b, c))))
        else:
            k0 = 2 * np.pi / b
            T = ph.Device("splitter", 10, "9pt-D4-M", 3, k0).transmission(
                load_design("splitter", 10, a, worst), ph.reference_power(10, "9pt-D4-M", 3, k0))
            out.append(dict(kind=kind, scheme=a, wavelength=b, seed=worst, T=float(T.sum())))
        print(out[-1], flush=True)
    with open(os.path.join(SHARDS, "_b2s_%d.json" % i), "w") as f:
        json.dump(out, f)


def collect_study():
    rows = []
    for f in sorted(glob.glob(os.path.join(SHARDS, "_b2s_*.json"))):
        with open(f) as g:
            rows += json.load(g)
    expected = study_jobs()
    by_job = {(r["kind"], r["device"], r["scheme"], r["refine"]) if r["kind"] == "converge"
              else (r["kind"], r["scheme"], r["wavelength"], 0): r for r in rows}
    if len(rows) != len(expected) or set(by_job) != set(expected):
        raise SystemExit("missing, duplicate or unexpected study results")
    rows = [by_job[job] for job in expected]
    index = [dict(kind="index", ppw=p, scheme=s, error=slab_index_error(p, s))
             for p in (10, 12, 16, 20, 24, 32, 48) for s in HELMHOLTZ_SCHEMES]
    with open(os.path.join(OUT, "bench2_study.json"), "w") as f:
        json.dump(rows + index, f, indent=0)


def timing():
    out = []
    rho = load_design("bend", 12, "5pt", 0)
    for scheme, refine in [(s, 1) for s in HELMHOLTZ_SCHEMES] + [("5pt", 3), ("5pt", 4)]:
        dev = ph.Device("bend", 12, scheme, refine)
        best = 1e9
        for _ in range(5 if refine == 1 else 2):
            t0 = time.process_time()
            if refine == 1:
                dev.transmission_and_gradient(rho, 1.0)
            else:
                dev.amplitudes(rho)
            best = min(best, time.process_time() - t0)
        out.append(dict(scheme=scheme, ppw=12 * refine, unknowns=dev.n ** 2, seconds=best,
                        gradient=refine == 1, lu_megabytes=dev.solver.factor_nnz * 20 / 1e6))
        print(out[-1], flush=True)
    with open(os.path.join(OUT, "bench2_timing.json"), "w") as f:
        json.dump(out, f, indent=0)


if __name__ == "__main__":
    if sys.argv[1] in ("design", "study"):
        dict(design=run_shard, study=study)[sys.argv[1]](int(sys.argv[2]), int(sys.argv[3]))
    else:
        dict(collect=collect, collect_study=collect_study, timing=timing)[sys.argv[1]]()
