"""Paired inverse-design experiment. Run with single-threaded BLAS."""

import json
import resource
import sys
from pathlib import Path
from time import perf_counter

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from optifab.lattice import inertia, release
from studies.lattice import inverse, supercell
from studies.lattice.native import Native
from verify_guards import strict_read_json

ARMS = {
    "cartesian_1": (1, False),
    "gram_1": (1, True),
    "cartesian_4": (4, False),
    "gram_4": (4, True),
    "gram_2": (2, True),
}
SEED = 18427
ROTATION_SEED = 51791


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def run(cases, kernel):
    return {name: [inverse.optimize(t, phases, radial, kernel) for t in cases]
            for name, (phases, radial) in ARMS.items()}


def screen(paths, phases):
    """Replay every final design. Compare exact signs with explicit torus spectra."""
    parity = quarter = released = false_stable = 0
    minimum = np.inf
    for path in paths:
        step = path[-1]
        x = step.exact()
        require(inertia(x, 1).is_pos_def, "unstable Γ")
        stable = {}
        for n in (2, 4):
            signs = inertia(x, n)
            eigen = np.linalg.eigvalsh(supercell.assemble(step.theta, n))
            require(np.min(np.abs(eigen)) > 1e-10, "unresolved supercell sign")
            require(signs.neg == np.count_nonzero(eigen < 0) and not signs.zero,
                    "supercell and exact inertia disagree")
            stable[n] = signs.is_pos_def
        minimum = min(minimum, eigen[0])
        parity += not stable[2]
        quarter += stable[2] and not stable[4]
        if phases == 4:
            admitted = release(x)
            released += admitted
            false_stable += int(admitted and eigen[0] <= 0)
    counts = [len(p) - 1 for p in paths]
    require(phases == 1 or not parity, "failed optimized parity constraint")
    if phases == 4:
        require(released == len(paths) and not false_stable, "failed exact release audit")
    return dict(converged=len(paths), parity_fail=parity, quarter_only=quarter,
                four_fail=parity + quarter, min_eigenvalue=minimum,
                exact_releases=released if phases == 4 else None,
                false_stable=false_stable if phases == 4 else None,
                iterations=sum(counts), median_iterations=np.median(counts),
                p95_iterations=np.percentile(counts, 95), max_iterations=max(counts),
                median_objective=np.median([p[-1].objective for p in paths]))


def rotation_audit(cases, paths, kernel, count=24):
    """Check every accepted step. A shorter path stays at its final design."""
    rng = np.random.default_rng(ROTATION_SEED)
    rotations = [inverse.rotation(rng) for _ in range(count)]
    results = {}
    for name, (phases, radial) in ARMS.items():
        if phases == 2:
            continue
        obj = theta = response = final = length = 0
        for target, base in zip(cases, paths[name], strict=True):
            for r in rotations:
                other = inverse.optimize(target.rotated(r), phases, radial, kernel)
                length = max(length, abs(len(base) - len(other)))
                final = max(final, abs(base[-1].objective - other[-1].objective))
                for j in range(max(len(base), len(other))):
                    a, b = base[min(j, len(base)-1)], other[min(j, len(other)-1)]
                    obj = max(obj, abs(a.objective - b.objective))
                    theta = max(theta, np.max(np.abs(a.theta - b.theta)))
                    response = max(response, np.max(np.abs(r @ a.response - b.response)))
        if radial:
            require(not length and max(obj, theta, response) <= 1e-11,
                    f"rotation mismatch in {name} ({obj}, {theta}, {response}, {length})")
        results[name] = dict(path_J=obj, final_J=final, theta=theta, response=response,
                             length_gap=length)
    return results


def overhead(cases, paths):
    """Paired differences in physical quantities, excluding all log barriers."""
    def terms(step, case):
        error = step.response - case.desired
        return step.objective, step.theta[:3].sum(), np.sum(error * error) / 2

    delta = [np.subtract(terms(full[-1], t), terms(naive[-1], t))
             for t, naive, full in zip(cases, paths["cartesian_1"], paths["gram_4"], strict=True)]
    return {name: dict(median=np.median(d), p95=np.percentile(d, 95))
            for name, d in zip(("objective", "variable_mass", "mismatch"), np.transpose(delta))}


def throughput(cases, paths, native):
    designs = [p[-1].theta for p in paths["gram_4"]]
    results = {}
    for label, kernel in (("c11", native), ("numpy", inverse.python_kernel)):
        kernel(designs[0], 4)
        start = perf_counter()
        for _ in range(20):
            for x in designs:
                kernel(x, 4)
        evaluation = (perf_counter() - start) / (20 * len(cases))
        start = perf_counter()
        solved = [inverse.optimize(t, 4, True, kernel)[-1] for t in cases]
        optimization = (perf_counter() - start) / len(cases)
        for a, b in zip(solved, designs, strict=True):
            require(np.max(np.abs(a.theta - b)) < 1e-8, "backend changed optimum")
        start = perf_counter()
        for step in solved:
            require(release(step.exact()), "timed design refused")
        total = optimization + (perf_counter() - start) / len(cases)
        results[label] = {key: dict(per_second=1 / sec, ms=1000 * sec)
                          for key, sec in (("evaluation", evaluation), ("optimization", optimization),
                                           ("with_release", total))}
    return results


def check_record(report):
    """Pin the paired outcomes while allowing machine-dependent roundoff and timing."""
    saved = strict_read_json(Path(__file__).with_name("results.json"))
    for field in ("targets", "seed", "rotations_per_target"):
        require(report[field] == saved[field], f"changed experiment field {field}")
    for arm, reference in saved["arms"].items():
        observed = report["arms"][arm]
        for field in ("converged", "parity_fail", "quarter_only", "four_fail",
                      "exact_releases", "false_stable"):
            require(observed[field] == reference[field], f"changed {arm} {field}")
        require(abs(observed["median_objective"] - reference["median_objective"]) < 1e-8,
                f"changed {arm} objective")


def main():
    start = perf_counter()
    native = Native()
    cases = list(inverse.targets(SEED, 120))
    paths = run(cases, native)
    require(release(paths["gram_4"][0][0].exact()), "unstable starting design")
    report = {"targets": len(cases), "seed": SEED, "rotations_per_target": 24,
              "arms": {name: screen(group, ARMS[name][0]) for name, group in paths.items()},
              "overhead": overhead(cases, paths), "throughput": throughput(cases, paths, native),
              "rotations": rotation_audit(cases, paths, native)}
    report["elapsed_s"] = perf_counter() - start
    report["peak_rss_kib_linux"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(json.dumps(report, indent=2, allow_nan=False))
    check_record(report)


if __name__ == "__main__":
    main()
