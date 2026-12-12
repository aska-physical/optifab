"""Four-bucket interferometer replay. Run from a checkout after building the C kernels."""

import argparse
import json
import sys
from functools import lru_cache
from pathlib import Path
from time import perf_counter_ns

import numpy as np
from scipy.fft import dctn, idctn
from scipy.ndimage import distance_transform_edt, median_filter
from scipy.sparse.linalg import LinearOperator, cg

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from optifab.optics import NoConsensus, unwrap

TURN = 2 * np.pi
METHODS = ("itoh", "poisson", "median", "quartic")
RATES = (0, 5, 10, 15, 25)


def principal(x):
    return np.pi - np.remainder(np.pi - x, TURN)


def undersampled(field, mask):
    for axis in (0, 1):
        inside = mask[1:] & mask[:-1] if axis == 0 else mask[:, 1:] & mask[:, :-1]
        if np.max(abs(np.diff(field, axis=axis)[inside])) >= np.pi:
            return True
    return False


@lru_cache
def grid(n):
    coord = (2 * np.arange(n) + 1) / n - 1
    x, y = np.meshgrid(coord, coord)
    r2 = x*x + y*y
    # Piston, tilt pair, defocus, astigmatism, coma, trefoil and spherical.
    modes = np.array([x, y, 2*r2-1, x*x-y*y, 2*x*y, (3*r2-2)*x, (3*r2-2)*y,
                      x*(x*x-3*y*y), y*(3*x*x-y*y), 6*r2*(r2-1)+1])
    return r2 <= 1, modes


def pupil(rng, n, waves):
    mask, modes = grid(n)
    field = np.einsum("i,ijk->jk", rng.normal(size=len(modes)), modes)
    return field * (waves * TURN / np.ptp(field[mask])) + rng.uniform(-np.pi, np.pi)


def measure(rng, field):
    # Four exposures in photoelectrons, Poisson noise, 12-bit ADC at 16 e-/count.
    def bucket(angle):
        charge = rng.poisson(32000 + 24000*np.cos(field + angle))
        return np.clip(np.rint(charge / 16), 0, 4095)
    return np.arctan2(bucket(-np.pi/2) - bucket(np.pi/2), bucket(0) - bucket(np.pi))


def damage(rng, mask, rate, pattern):
    count = round(mask.sum() * rate / 100)
    bad = np.zeros_like(mask)
    if pattern == "iid":
        bad.flat[rng.choice(np.flatnonzero(mask), count, replace=False)] = True
        values = np.where(rng.random(count) < 0.5, 0, rng.uniform(-np.pi, np.pi, count))
    else:
        # Dust patches can overlap. Clip the last patch to match the iid budget.
        n = len(mask)
        for centre in rng.permutation(np.flatnonzero(mask)):
            if count == 0:
                break
            i, j = divmod(centre, n)
            region = np.s_[max(i-1, 0):i+2, max(j-1, 0):j+2]
            a, b = np.nonzero(mask[region] & ~bad[region])
            bad[region][a[:count], b[:count]] = True
            count -= min(len(a), count)
        values = np.zeros(bad.sum())
    return bad, values


def itoh(y):
    # Every in-pupil row path starts at the central column, inside the disc.
    mid = len(y) // 2
    spine = np.unwrap(y[:, mid])[:, None]
    right = np.unwrap(y[:, mid:], axis=1)
    left = np.unwrap(y[:, mid::-1], axis=1)
    return np.hstack((left[:, :0:-1], right)) + spine - y[:, mid, None]


def divergence(dx, dy):
    out = np.zeros((dy.shape[0] + 1, dx.shape[1] + 1))
    out[:, 1:] += dx
    out[:, :-1] -= dx
    out[1:] += dy
    out[:-1] -= dy
    return out


@lru_cache
def disc_solver(n):
    """DCT Neumann inverse preconditions the exact in-pupil normal equations."""
    mask, _ = grid(n)
    ex = mask[:, 1:] & mask[:, :-1]
    ey = mask[1:] & mask[:-1]
    lam = 4 * np.sin(np.arange(n) * np.pi / (2*n))**2
    spectrum = lam[:, None] + lam
    spectrum[0, 0] = 1
    inv = 1 / spectrum
    inv[0, 0] = 0

    def laplace(v):
        z = v.reshape(n, n)
        return divergence(np.diff(z, axis=1)*ex, np.diff(z, axis=0)*ey).ravel()

    def inverse(v):
        z = dctn(v.reshape(n, n), norm="ortho")
        return idctn(z*inv, norm="ortho").ravel()

    def op(f):
        return LinearOperator((n*n, n*n), matvec=f, dtype=np.float64)
    return ex, ey, op(laplace), op(inverse)


def poisson(y):
    mask, _ = grid(len(y))
    ex, ey, laplace, inverse = disc_solver(len(y))
    rhs = divergence(principal(np.diff(y, axis=1))*ex, principal(np.diff(y, axis=0))*ey)
    solution, status = cg(laplace, rhs.ravel(), M=inverse, rtol=1e-11, maxiter=100)
    if status:
        raise RuntimeError(f"masked Poisson solve failed ({status})")
    z = solution.reshape(y.shape)
    # Fix the unknown piston by fitting measured phasors.
    return z + np.angle(np.sum(np.exp(1j*(y[mask]-z[mask]))))


@lru_cache
def nearest(n):
    return tuple(distance_transform_edt(~grid(n)[0], return_distances=False, return_indices=True))


def median_poisson(y):
    extended = y[nearest(len(y))]
    c = median_filter(np.cos(extended), size=3)
    s = median_filter(np.sin(extended), size=3)
    return poisson(np.arctan2(s, c))


def evaluate(y, field, mask, bad, counts):
    results = {}
    for name, method in zip(METHODS, (itoh, poisson, median_poisson, unwrap)):
        refused = False
        start = perf_counter_ns()
        if name == "quartic":
            try:
                fit = method(y, mask, tolerance=0.04)
            except NoConsensus as exc:
                refused = True
                fit = exc.candidate
            z, integer, rejected = fit
        else:
            z = method(y)
            integer = np.rint((z-y)/TURN)
        elapsed = perf_counter_ns() - start
        # Evaluation alone may use the true field to remove a single integer piston.
        shift = np.rint(np.median((z-field)[mask])/TURN)
        error = (z-field)[mask] - TURN*shift
        ok = mask & ~bad
        stats = dict(mse=np.mean(error**2), tear=np.mean(np.abs(error) >= np.pi),
                     accuracy=np.mean(integer[ok]-shift == counts[ok]), ms=elapsed/1e6)
        if name == "quartic":
            stats.update(refused=refused, fp=np.mean(rejected[ok]),
                         recall=np.mean(rejected[bad]) if bad.any() else None)
        results[name] = stats
    return results


def summarise(rows):
    out = {}
    for method in METHODS:
        stats = [r[method] for r in rows]
        result = {}
        for key in stats[0]:
            values = [s[key] for s in stats if s[key] is not None]
            if values:
                result[key] = float(np.mean(values))
        result["rmse"] = result.pop("mse")**0.5
        result["fps"] = 1000 / result["ms"]
        out[method] = result
    return dict(frames=len(rows), **out)


def run(repeats=3):
    rng = np.random.default_rng(76412)
    rows = []
    for n in (64, 128):
        mask, modes = grid(n)
        warm = pupil(rng, n, 2)
        evaluate(principal(warm), warm, mask, ~mask, np.rint(warm/TURN))
        for _ in range(repeats):
            for waves in (2, 4, 6, 8):
                for pattern in ("iid", "cluster"):
                    for rate in RATES:
                        truth = pupil(rng, n, waves)
                        y = measure(rng, truth)
                        reference = np.rint((truth-y)/TURN)
                        bad, values = damage(rng, mask, rate, pattern)
                        ok = mask & ~bad
                        y[bad] = values
                        scrambled = y.copy()
                        scrambled[ok] = rng.permutation(y[ok])
                        # Out-of-model tool ripple. Same pupil, tilt and damaged samples.
                        ripple = truth + 0.35*np.sin(7*np.pi*modes[0] + 3*np.pi*modes[1])
                        other = measure(rng, ripple)
                        other[bad] = values
                        for label, observed, field, counts in (
                                ("signal", y, truth, reference),
                                ("scrambled", scrambled, truth, reference),
                                ("ripple", other, ripple, np.rint((ripple-other)/TURN))):
                            observed[~mask] = 0
                            stats = evaluate(observed, field, mask, bad, counts)
                            rows.append(dict(kind=label, size=n, pattern=pattern, rate=rate,
                                             undersampled=undersampled(field, mask), **stats))
    main = [r for r in rows if r["kind"] == "signal"]
    result = {kind: summarise([r for r in rows if r["kind"] == kind])
              for kind in ("signal", "scrambled", "ripple")}
    result["rates"] = {str(p): summarise([r for r in main if r["rate"] == p]) for p in RATES}
    for label, exceeds in (("sub_nyquist", False), ("aliased", True)):
        subset = [r for r in main if r["undersampled"] == exceeds]
        if subset:
            result[label] = summarise(subset)
    result["groups"] = {f"{n}-{pattern}-{p}": summarise([r for r in main
                        if (r["size"], r["pattern"], r["rate"]) == (n, pattern, p)])
                        for n in (64, 128) for pattern in ("iid", "cluster") for p in RATES}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    report = run()
    if args.json:
        args.json.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "groups"}, indent=2, allow_nan=False))
    fit = report["signal"]["quartic"]
    if (fit["refused"] or fit["tear"] or fit["accuracy"] != 1 or fit["rmse"] >= 0.001
            or fit["recall"] < 0.95 or fit["fp"] > 0.001):
        raise ArithmeticError("wavefront regression on the calibrated pupils")
    for control in ("scrambled", "ripple"):
        if report[control]["quartic"]["refused"] != 1:
            raise ArithmeticError(f"accepted a {control} control")
