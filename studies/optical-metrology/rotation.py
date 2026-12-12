"""Seeded mirror calibration, seam measurements and reflected-ray errors."""

import argparse
import json
import sys
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import numpy as np
from scipy.spatial.transform import Rotation

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from optifab.optics import align_batch, blend, hinge


def unit(v):
    return v / np.linalg.norm(v, axis=-1, keepdims=True)


def apply(r, x):
    return np.einsum("...ij,...j->...i", r, x)


def rms(v):
    return float(np.sqrt(np.mean(v**2)))


def angle(r, truth):
    d = r @ truth.swapaxes(-1, -2)
    # atan2 retains the small residual that acos(trace) rounds to zero.
    sine = np.linalg.norm(d - d.swapaxes(-1, -2), axis=(-1, -2)) / np.sqrt(2)
    return np.arctan2(sine, np.trace(d, axis1=-1, axis2=-2) - 1)


def kabsch(src, dst):
    u, _, vh = np.linalg.svd(dst.swapaxes(-1, -2) @ src)
    u[..., :, 2] *= np.sign(np.linalg.det(u @ vh))[..., None]
    return u @ vh


def tilt(a):
    c, s = np.cos(a), np.sin(a)
    z, o = np.zeros_like(c), np.ones_like(c)
    return np.stack([c, z, s, z, o, z, -s, z, c], axis=-1).reshape(c.shape + (3, 3))


def split(src, dst, base, grid=False):
    """Least-squares y tilts about one global fitted frame, split at x=0."""
    frames = []
    for mask in (src[:, 0] < 0, src[:, 0] >= 0):
        x = src[mask] @ base.swapaxes(-1, -2)
        y = dst[..., mask, :]
        # Maximise A cos(a) + B sin(a). The historical fit used a 1 mrad grid.
        a = np.sum(x[..., 0]*y[..., 0] + x[..., 2]*y[..., 2], axis=-1)
        b = np.sum(x[..., 2]*y[..., 0] - x[..., 0]*y[..., 2], axis=-1)
        phi = np.arctan2(b, a)
        if grid:
            phi = np.round(np.clip(phi, -0.4, 0.4), 3)
        frames.append(tilt(phi) @ base)
    return frames


def bifocal():
    rng = np.random.default_rng(137)
    src = rng.normal(size=(600, 3))
    src[:, 2] = abs(src[:, 2]) + 0.5
    src = unit(src)
    side = np.where(src[:, :1] < 0, -1, 1)
    clean = apply(tilt(0.24 * side[:, 0]), src)
    obs = unit(clean + 0.015 * side * [0, 1, -0.5])
    base = kabsch(src, obs)
    left, right = split(src, obs, base, grid=True)
    a = np.linspace(-1, 1, 41)
    crease = np.column_stack([np.zeros_like(a), np.sin(a), np.cos(a)])

    def score(pred, delta):
        return {
            "clean_chord_rms": rms(np.linalg.norm(pred - clean, axis=1)),
            "observed_chord_rms": rms(np.linalg.norm(pred - obs, axis=1)),
            "bridge_jump": float(np.linalg.norm(delta[:, 1])),
            "crease_max_jump": float(np.linalg.norm(crease @ delta.T, axis=1).max()),
        }

    result = {
        "global": score(src @ base.T, np.zeros((3, 3))),
        "split": score(np.where(side < 0, src @ left.T, src @ right.T), right - left),
    }
    for width in (0.01, 0.05, 0.2):
        pred = np.array([blend(left, right, x[0], width) @ x for x in src])
        # Sample distinct positions so a hard switch would still register.
        eps = 1e-15
        delta = blend(left, right, eps, width) - blend(left, right, -eps, width)
        key = f"half_width_{width}"
        result[key] = score(pred, delta)
        result[key]["transition_count"] = int(np.count_nonzero(abs(src[:, 0]) < width))
    return result


def single_chart(r):
    """Direct one-chart inverse with an explicit refusal at the cut."""
    denom = 1 + np.trace(r, axis1=1, axis2=2)
    ok = denom > 0
    a = r[ok]
    s = (a.swapaxes(1, 2) - a) / denom[ok, None, None]
    estimate = np.linalg.solve(np.eye(3) + s, np.eye(3) - s)
    return {
        "refused": int(np.count_nonzero(~ok)),
        "max_frobenius_returned": float(np.linalg.norm(estimate - a, axis=(1, 2)).max(initial=0)),
    }


def poses(rng):
    n = 1024
    axes = unit(rng.normal(size=(n, 3)))
    yield "near", Rotation.from_rotvec(axes * rng.uniform(0, 0.01, (n, 1))).as_matrix()
    yield "haar", Rotation.random(n, random_state=rng).as_matrix()
    angles = np.pi - rng.uniform(0, 1e-6, (n, 1))
    yield "antipodal_band", Rotation.from_rotvec(axes * angles).as_matrix()
    yield "half_turn", 2 * axes[:, :, None] * axes[:, None, :] - np.eye(3)
    seam = np.arccos(-0.75)
    yield "switch", Rotation.from_rotvec(np.vstack([
        axes[:256] * (seam - 1e-13), axes[:256] * (seam + 1e-13)
    ])).as_matrix()


def sweep(src, truth):
    target = src @ truth.swapaxes(1, 2)
    fit = align_batch(src, target)
    converted, charts = zip(*(hinge(r) for r in truth))
    delta = np.array([blend(np.eye(3), r, 1e-14, 1) - blend(np.eye(3), r, -1e-14, 1)
                      for r in truth])
    result = {
        "count": len(truth),
        "charts": np.bincount(charts, minlength=4).tolist(),
        "max_hinge_frobenius": float(np.linalg.norm(converted - truth, axis=(1, 2)).max()),
        "max_fit_frobenius": float(np.linalg.norm(fit - truth, axis=(1, 2)).max()),
        "max_fit_rad": float(angle(fit, truth).max()),
        "max_spatial_step_frobenius": float(np.linalg.norm(delta, axis=(1, 2)).max()),
        "single_chart": single_chart(truth),
    }
    for key, value in result.items():
        if key.startswith("max_") and not value < 1e-12:
            raise ArithmeticError(f"{key} exceeded tolerance, got {value}")
    return result


def timing(near, src, noise=0):
    """Use identical reference rays, targets and batch size for both solvers."""
    truth = np.tile(near, (8, 1, 1))
    target = np.ascontiguousarray(src @ truth.swapaxes(1, 2))
    if noise:
        target = unit(target + noise * np.random.default_rng(231).normal(size=target.shape))
    expected = kabsch(src, target) if noise else truth
    functions = {"hinge": align_batch, "kabsch": kabsch}
    samples = {name: [] for name in functions}
    for method in functions.values():
        if np.max(abs(method(src, target) - expected)) > 1e-12:
            raise ArithmeticError("incorrect near-axis fit")
    for i in range(10):
        order = functions if i % 2 else reversed(functions)
        for name in order:
            start = perf_counter_ns()
            functions[name](src, target)
            samples[name].append((perf_counter_ns() - start) / len(target))
    ns = {key: median(values) for key, values in samples.items()}
    return {
        "batch_size": len(target),
        "ray_count": len(src),
        "component_sigma": noise,
        "ns_per_pose": ns,
        "speed_ratio": ns["kabsch"] / ns["hinge"],
    }


def reflect_chain(poses):
    # Alternating normal offsets place mirror centres on both sides of the split.
    normals = unit(np.array([[-0.1, 0, 1], [0.1, 0, 1]] * 2))
    ray = np.array([0., 0., -1.])
    for n in apply(poses.reshape(-1, 4, 3, 3), normals).transpose(1, 0, 2):
        ray = ray - 2 * np.sum(n * ray, axis=1, keepdims=True) * n
    return ray


def chains(src, rng):
    truth = Rotation.random(256 * 4, random_state=rng).as_matrix()
    rays = reflect_chain(truth)
    clean = src @ truth.swapaxes(1, 2)
    gaussian = unit(clean + 0.0005 * rng.normal(size=clean.shape))
    spikes = gaussian.copy()
    indices = rng.random(clean.shape[:2]).argsort(axis=1)
    bad = np.arange(len(clean))[:, None], indices[:, :2]
    spikes[bad] = unit(spikes[bad] + 0.05 * rng.normal(size=spikes[bad].shape))
    # Independent permutations preserve each normal cloud and remove correspondence.
    null = np.take_along_axis(
        spikes, rng.random(clean.shape[:2]).argsort(axis=1)[..., None], axis=1
    )

    def score(fit):
        pred = reflect_chain(fit)
        err = np.arctan2(np.linalg.norm(np.cross(rays, pred), axis=1), np.sum(rays*pred, axis=1))
        return {"pose_rms_rad": rms(angle(fit, truth)), "exit_ray_rms_rad": rms(err)}

    results = {}
    for name, obs in (("gaussian", gaussian), ("spikes", spikes), ("permuted", null)):
        base = kabsch(src, obs)
        left, right = split(src, obs, base)
        hard = np.where((np.arange(len(obs)) % 2)[:, None, None] == 0, left, right)
        results[name] = {
            "kabsch": score(base),
            "split": score(hard),
            "huber": score(align_batch(src, obs, huber=0.0015)),
        }
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    rng = np.random.default_rng(6621)
    src = unit(np.column_stack([rng.normal(size=(12, 2)), np.ones(12)]))
    groups = dict(poses(rng))
    results = {
        "noiseless": {name: sweep(src, rows) for name, rows in groups.items()},
        "bifocal": bifocal(),
        "chains": chains(src, rng),
        "timing": timing(groups["near"], np.eye(3)),
        "timing_general": timing(groups["near"], src),
        "timing_noisy": timing(groups["near"], src, noise=0.0005),
    }
    report = json.dumps(results, indent=2, allow_nan=False)
    if args.json:
        args.json.write_text(report + "\n", encoding="utf-8")
    print(report)
    seam = results["bifocal"]
    transition = seam["half_width_0.01"]
    if (abs(seam["split"]["crease_max_jump"] - 0.474433) > 1e-6
            or transition["crease_max_jump"] >= 1e-12
            or 10*transition["observed_chord_rms"] >= seam["global"]["observed_chord_rms"]):
        raise ArithmeticError("bifocal seam regression")
    spikes = results["chains"]["spikes"]
    for method in ("kabsch", "split"):
        if spikes["huber"]["exit_ray_rms_rad"] >= spikes[method]["exit_ray_rms_rad"]:
            raise ArithmeticError(f"chain regression against {method} on spiked rays")


if __name__ == "__main__":
    main()
