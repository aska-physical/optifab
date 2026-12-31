"""Rebuild every table in README.md from results/*.json.

    python make_tables.py          rewrite the blocks between the table markers
    python make_tables.py --check  exit 1 if README.md is out of date
"""
import json
import os
import re
import sys

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCHEMES = ("5pt", "5pt-tuned", "9pt-D4", "9pt-D4-Helmholtz", "9pt-D4-M")


def load(name):
    with open(os.path.join(ROOT, "results", name)) as f:
        return json.load(f)


def md(head, rows):
    return "\n".join(["| " + " | ".join(head) + " |", "| :--- |" + " ---: |" * (len(head) - 1)]
                     + ["| " + " | ".join(str(c) for c in r) + " |" for r in rows])


def db(t):
    return 10 * np.log10(t)


def required():
    rows = {(r["domain"], r["scheme"]): r for r in load("bench1_table.json")["required"]}
    out = []
    for (domain, s), r in rows.items():
        base = rows[domain, "5pt"]["ppw_1deg"] / r["ppw_1deg"]
        out.append((domain, "`%s`" % s if "context" not in s else s, "%.1f" % r["ppw_1deg"],
                    "%.1f" % r["ppw_10deg"], "%.2fx" % base))
    return md(("domain", "scheme", "PPW for 1°", "PPW for 10°", "spacing vs five-point at 1°"), out)


def dispersion():
    out = []
    for r in load("bench1_table.json")["rows"]:
        if r["ppw"] in (8, 10, 12, 20, 32):
            e = r["error"]
            out.append((r["domain"], "`%s`" % r["scheme"], r["ppw"], "%+.4f" % (100 * e[0]), "%+.4f" % (100 * e[-1]),
                        "%.4f" % (100 * r["anisotropy"]), "%.2f" % r["phase20"]))
    return md(("domain", "scheme", "PPW", "speed error at 0° (%)", "speed error at 45° (%)",
               "angular spread (percentage points)", "worst phase over 20 wavelengths (°)"), out)


def time_cost():
    rows = load("bench1_time.json")
    out = [("`%s`" % r["scheme"], r["ppw"], "%.2f" % r["worst"], "%.3f" % r["seconds"], "%.1f" % r["megabytes"],
            "%.1f" % (1e9 * r["seconds"] / r["steps"] / r["n"] ** 2)) for r in rows]
    return md(("scheme", "PPW", "measured worst phase (°)", "CPU s", "MB", "ns / cell / step"), out)


def freq_cost():
    out = [("`%s`" % r["scheme"], r["ppw"], r["n"] ** 2, "%.2f" % r["worst"], "%.2f" % r["factor_seconds"],
            "%.2f" % r["gigabytes"]) for r in load("bench1_freq.json")]
    return md(("scheme", "PPW", "unknowns", "measured worst phase (°)", "factor CPU s", "LU GB"), out)


def group(rows, **kw):
    return [r for r in rows if all(r[k] == v for k, v in kw.items())]


def design():
    rows = load("bench2.json")
    out = []
    for name in ("bend", "splitter"):
        for ppw in (10, 12):
            for s in SCHEMES:
                g = group(rows, device=name, ppw=ppw, scheme=s)
                c, f, cb, fb = (db(np.array([sum(r[k]) for r in g])) for k in
                                ("coarse", "fine", "coarse_binary", "fine_binary"))
                out.append((name, ppw, "`%s`" % s, "%.3f" % np.median(c), "%.3f" % np.median(f), "%.3f" % f.mean(),
                            "%.3f" % f.min(), "%.3f" % (c - f).mean(), "%.3f" % np.median(fb),
                            "%.3f" % np.abs(cb - fb).mean()))
    return md(("device", "PPW", "design solver", "coarse median (dB)", "fine median (dB)", "fine mean (dB)",
               "fine minimum (dB)", "mean coarse minus fine (dB)", "binary fine median (dB)",
               "binary mean absolute gap (dB)"), out)


def paired():
    rows = load("bench2.json")
    key = {(r["device"], r["ppw"], r["seed"], r["scheme"]): r for r in rows}
    out = []
    for a, b in (("9pt-D4-Helmholtz", "5pt"), ("9pt-D4-M", "5pt"), ("5pt-tuned", "5pt"), ("9pt-D4", "5pt"),
                 ("9pt-D4-Helmholtz", "5pt-tuned"), ("9pt-D4-M", "5pt-tuned")):
        for field, label in (("fine", "grey-scale"), ("fine_binary", "binary")):
            d = np.array([db(sum(key[k[:3] + (a,)][field])) - db(sum(key[k[:3] + (b,)][field]))
                          for k in key if k[3] == a])
            w = int((d > 0).sum())
            out.append(("`%s` - `%s`" % (a, b), label, "%+.3f" % np.median(d), "%+.3f" % d.mean(),
                        "%d / %d" % (w, d.size)))
    return md(("paired difference on the fine grid (dB)", "structure", "median", "mean", "wins"), out)


def convergence():
    rows = group(load("bench2_study.json"), kind="converge")
    ref = {d: group(rows, device=d, scheme="9pt-D4-M", refine=8)[0] for d in ("bend", "splitter")}
    out = []
    for d in ref:
        for s in SCHEMES:
            for r in sorted(group(rows, device=d, scheme=s), key=lambda r: r["refine"]):
                if r["refine"] == 8:
                    continue
                e = (r["phase"] - ref[d]["phase"] + 180) % 360 - 180
                out.append((d, "`%s`" % s, 12 * r["refine"], "%.4f" % r["T"], "%+.4f" % (r["T"] - ref[d]["T"]), "%+.2f" % e))
    return md(("device", "solver", "PPW", "T", "T error", "output phase error (°)"), out)


def index():
    rows = group(load("bench2_study.json"), kind="index")
    ppws = sorted({r["ppw"] for r in rows})
    return md(("scheme",) + tuple("%d PPW" % p for p in ppws),
              [("`%s`" % s,) + tuple("%+.3f" % (100 * group(rows, scheme=s, ppw=p)[0]["error"]) for p in ppws)
               for s in SCHEMES])


def spectrum():
    rows = group(load("bench2_study.json"), kind="spectrum")
    waves = sorted({r["wavelength"] for r in rows})
    return md(("fine-grid transmission (dB) at wavelength (µm)",) + tuple("%.3f" % w for w in waves),
              [("designed with `%s`" % s,) + tuple("%.2f" % db(group(rows, scheme=s, wavelength=w)[0]["T"]) for w in waves)
               for s in ("5pt", "9pt-D4-Helmholtz")])


def design_cost():
    return md(("scheme", "PPW", "unknowns", "CPU s per evaluation", "LU MB"),
              [("`%s`%s" % (r["scheme"], "" if r["gradient"] else " (field only)"), r["ppw"], r["unknowns"],
                "%.3f" % r["seconds"], "%.0f" % r["lu_megabytes"]) for r in load("bench2_timing.json")])


def aberration():
    b = load("bench3.json")
    out = []
    for r in b["smooth"]["rows"]:
        if r["target"] == "axial" and r["ppw"] in (6, 8, 10, 12, 16, 20, 32, 40):
            o = [group(b[e]["rows"], scheme=r["scheme"], ppw=r["ppw"], target=t)[0]
                 for e in ("smooth", "sharp") for t in ("axial", "steered")]
            out.append(("`%s`" % r["scheme"], r["ppw"]) + tuple("%.2f" % x["differential_rms_deg"] for x in o)
                       + ("%.1f" % o[1]["mean_deg"], "%.3f" % o[0]["seconds"], "%.3f" % o[1]["seconds"]))
    return md(("scheme", "PPW", "axial RMS (°)", "steered RMS (°)", "sharp axial RMS (°)", "sharp steered RMS (°)",
               "smooth steered mean error (°)", "smooth axial CPU s", "smooth steered CPU s"), out)


def planning_cost():
    rows = load("bench3.json")["smooth"]["rows"]
    plain = group(rows, target="steered", scheme="5pt", ppw=40)[0]
    corrected = group(rows, target="steered", scheme="9pt-D4-LW", ppw=8)[0]
    return ("For smooth interfaces and the steered target, the corrected nine-point plan took "
            "%.3f CPU seconds at 8 PPW with %.3f° RMS phase error. The plain five-point plan took "
            "%.3f CPU seconds at 40 PPW with %.3f° RMS error. That is a %.1f× CPU-time ratio "
            "for these two runs at different resolutions." % (
                corrected["seconds"], corrected["differential_rms_deg"], plain["seconds"],
                plain["differential_rms_deg"], plain["seconds"] / corrected["seconds"]))


def focusing():
    b = load("bench3.json")
    out = []
    for t in ("axial", "steered"):
        ref = group(b["judge"], plan="reference plan", target=t)[0]
        for r in sorted(group(b["judge"], target=t), key=lambda r: (r["ppw"] and 1 + SCHEMES_T.index(r["plan"]), r["ppw"])):
            out.append((t, "`%s`" % r["plan"] if r["ppw"] else r["plan"], r["ppw"] or "-",
                        "%.2f" % db(r["at_target"] / ref["at_target"]), "%.3f" % r["offset"],
                        "%+.3f" % r["lateral_offset"], "%.2f" % r["sidelobe_db"], "%.2f" % r["width"]))
    return md(("target", "delays planned with", "PPW", "relative target signal (dB)", "peak offset (mm)", "lateral (mm)",
               "sidelobe (dB)", "width (mm)"), out)


SCHEMES_T = ("5pt", "9pt-D4", "9pt-D4-LW")


def prediction():
    b = load("bench3.json")
    out = []
    for t in ("axial", "steered"):
        ref = group(b["predict"], target=t, ppw=32)[0]
        for r in sorted(group(b["predict"], target=t), key=lambda r: (SCHEMES_T.index(r["solver"]), r["ppw"])):
            out.append((t, "`%s`" % r["solver"], r["ppw"],
                        "%.3f" % np.hypot(r["peak_x"] - ref["peak_x"], r["peak_z"] - ref["peak_z"]),
                        "%.2f" % r["sidelobe_db"], "%.2f" % r["width"]))
    return md(("target", "solver", "PPW", "focus error vs reference (mm)", "sidelobe (dB)", "width (mm)"), out)


def envelope():
    return md(("method", "step (periods)", "CPU s", "relative difference"),
              [(r["method"], "%.3f" % r["step_periods"], "%.2f" % r["seconds"] if r["seconds"] else "-",
                "%.1e" % r["error"] if r["error"] else "0") for r in load("bench3_envelope.json")])


TABLES = dict(required=required, dispersion=dispersion, time_cost=time_cost, freq_cost=freq_cost, design=design,
              paired=paired, convergence=convergence, index=index, spectrum=spectrum, design_cost=design_cost,
              aberration=aberration, planning_cost=planning_cost, focusing=focusing, prediction=prediction,
              envelope=envelope)

if __name__ == "__main__":
    if sys.argv[1:2] == ["--print"]:
        for name in sys.argv[2:] or TABLES:
            print("\n## %s\n%s" % (name, TABLES[name]()))
        raise SystemExit
    path = os.path.join(ROOT, "README.md")
    with open(path) as f:
        old = f.read()
    new = re.sub(r"(<!-- table:(\w+) -->\n).*?(<!-- end -->)",
                 lambda m: m[1] + "\n" + TABLES[m[2]]() + "\n\n" + m[3], old, flags=re.S)
    if "--check" in sys.argv:
        raise SystemExit(0 if new == old else "README tables are out of date")
    with open(path, "w") as f:
        f.write(new)
