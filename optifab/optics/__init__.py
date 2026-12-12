"""CPU optical metrology kernels. Build with `make -C optifab/optics`."""

import ctypes as ct
from functools import cache
from pathlib import Path
from typing import NamedTuple

import numpy as np

__all__ = ["NoConsensus", "Wavefront", "align", "align_batch", "blend", "hinge", "unwrap"]

_real = ct.c_double
_size = ct.c_size_t
_chart = ct.POINTER(ct.c_int)
_f64 = np.ctypeslib.ndpointer(np.float64, flags=("C_CONTIGUOUS", "ALIGNED"))
_u8 = np.ctypeslib.ndpointer(np.uint8, flags=("C_CONTIGUOUS", "ALIGNED"))
_i32 = np.ctypeslib.ndpointer(np.int32, flags=("C_CONTIGUOUS", "ALIGNED"))


@cache
def _library(name):
    try:
        lib = ct.CDLL(str(Path(__file__).with_name(f"lib{name}.so")))
    except OSError as exc:
        raise ImportError(f"Build the optical kernels with 'make -C optifab/optics' ({exc})") from exc
    if name == "phase":
        lib.of_unwrap.argtypes = [_size, _size, _f64, _u8, _real, _f64, _i32, _u8]
    else:
        lib.of_hinge.argtypes = [_f64, _f64, _chart]
        lib.of_align.argtypes = [_size, _f64, _f64, _real, _f64, _chart]
        lib.of_align_batch.argtypes = [_size, _size, _f64, _f64, _real, _f64]
        lib.of_blend.argtypes = [_f64, _f64, _real, _real, _f64]
    return lib


def _array(value, shape):
    a = np.require(value, dtype=np.float64, requirements=["C", "A"])
    if a.ndim != len(shape) or any(d is not None and d != n for d, n in zip(shape, a.shape)):
        raise ValueError(f"expected shape {shape}, got {a.shape}")
    return a


class Wavefront(NamedTuple):
    phase: np.ndarray
    wraps: np.ndarray
    outlier: np.ndarray


class NoConsensus(ValueError):
    """More than a quarter of the aperture was rejected. The candidate is for diagnostics only."""

    def __init__(self, candidate):
        self.candidate = candidate
        super().__init__("no wavefront consensus at the supplied tolerance")


def unwrap(wrapped, aperture=None, *, tolerance):
    """Fit a quartic pupil in radians. Use NaN for dead pixels, False outside.

    Returns smooth phase (centre fixed modulo 2π), signed integer wrap counts
    and a boolean rejection mask. Counts at rejected pixels are predictions.
    Raises NoConsensus if more than 25% fall outside tolerance (radians).
    """
    y = _array(wrapped, (None, None))
    if aperture is None:
        mask = np.ones(y.shape, dtype=np.uint8)
    else:
        mask = np.asarray(aperture, dtype=bool, order="C").view(np.uint8)
        if mask.shape != y.shape:
            raise ValueError("aperture and phase must have the same shape")
    g = np.empty_like(y)
    z = np.empty(y.shape, dtype=np.int32)
    bad = np.empty(y.shape, dtype=np.uint8)
    code = _library("phase").of_unwrap(*y.shape, y, mask, tolerance, g, z, bad)
    result = Wavefront(g, z, bad.view(bool))
    if code == 4:
        raise NoConsensus(result)
    if code == 3:
        raise MemoryError("wavefront workspace allocation failed")
    if code:
        raise ValueError("insufficient pupil rank" if code == 2 else "invalid wrapped pupil or tolerance")
    return result


def _check_rotation(code):
    if code:
        raise ValueError("ambiguous rotation" if code == 2 else "invalid rotation, unit rays or parameter")


def hinge(rotation):
    """Reconstruct a proper rotation in a bounded chart. Return (matrix, chart).

    Chart 0 is the identity chart. Charts 1, 2 and 3 use x, y and z half-turns.
    """
    out, chart = np.empty((3, 3)), ct.c_int()
    _check_rotation(_library("alignment").of_hinge(_array(rotation, (3, 3)), out, ct.byref(chart)))
    return out, chart.value


def align(source, target, huber=0):
    """Return (R, chart) fitting target ≈ source @ R.T for (n, 3) unit rays.

    Set huber to a positive chord distance to limit the influence of bad rays.
    """
    x = _array(source, (None, 3))
    y = _array(target, x.shape)
    out, chart = np.empty((3, 3)), ct.c_int()
    _check_rotation(_library("alignment").of_align(len(x), x, y, huber, out, ct.byref(chart)))
    return out, chart.value


def align_batch(source, targets, huber=0):
    """Fit a stack of (n, 3) target frames to one reference. Return (m, 3, 3)."""
    x = _array(source, (None, 3))
    y = _array(targets, (None, *x.shape))
    out = np.empty((len(y), 3, 3))
    _check_rotation(_library("alignment").of_align_batch(len(y), len(x), x, y, huber, out))
    return out


def blend(left, right, distance, half_width):
    """Interpolate two mirror frames across a seam at signed distance zero."""
    a, b = _array(left, (3, 3)), _array(right, (3, 3))
    out = np.empty((3, 3))
    _check_rotation(_library("alignment").of_blend(a, b, distance, half_width, out))
    return out
