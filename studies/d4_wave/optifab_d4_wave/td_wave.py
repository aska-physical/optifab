"""Time-domain scalar wave propagation:  u_tt = c^2 (Laplacian u + S).

``5pt``        second-order leapfrog on the five-point stencil
``9pt-D4``     second-order leapfrog on the 4:1 nine-point stencil
``9pt-D4-LW``  modified-equation (Lax-Wendroff) step built from two passes of the
               same 3x3 stencil; it cancels both the h^2 and dt^2 leading errors

Stability in a uniform medium, s = (c dt/h)^2:  1/2, 3/4 and (13 - sqrt(61))/8.
"""
import ctypes
import os
import shutil
import subprocess
import tempfile
from math import ceil, log, sqrt

import numpy as np

from .stencils import (LAX_WENDROFF_S_MAX_9, LEAPFROG_S_MAX_5, LEAPFROG_S_MAX_9,
                       TIME_SCHEMES, laplacian)

COURANT2_LIMIT = {"5pt": float(LEAPFROG_S_MAX_5), "9pt-D4": float(LEAPFROG_S_MAX_9),
                  "9pt-D4-LW": LAX_WENDROFF_S_MAX_9}
_lib = None


def kernel():
    """Compile the C99 kernel once per process; None if no compiler is present."""
    global _lib
    if _lib is None:
        gcc = shutil.which("gcc") or shutil.which("cc")
        if gcc is None:
            _lib = False
            return None
        source = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_kernel.c")
        with tempfile.TemporaryDirectory(prefix="optifab_") as tmp:
            so = os.path.join(tmp, "kernel.so")
            subprocess.run([gcc, "-std=c99", "-O3", "-march=native", "-ffp-contract=fast",
                            "-fno-math-errno", "-shared", "-fPIC", source, "-o", so], check=True)
            _lib = ctypes.CDLL(so)
        D, L = ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_long)
        n = ctypes.c_long
        _lib.wave_run.argtypes = [n, n, n, n, ctypes.c_int, D, D, D, D, D, D, D, D, D, D,
                                  n, L, D, n, L, D, L, D]
        _lib.wave_run.restype = ctypes.c_int
    return _lib or None


def _damping(n, npml, h, cmax, reflection=1e-6):
    def zeta(x):
        d = np.maximum(0.0, np.maximum(npml - x, x - (n - npml))) / max(npml, 1)
        return 3.0 * cmax * log(1.0 / reflection) / (2.0 * max(npml, 1) * h) * d ** 2
    return zeta(np.arange(n) + 0.5), zeta(np.arange(n + 1.0))


class WaveSolver:
    """Speed map c (nx, ny) on nodes, spacing h, step dt, PML of npml nodes."""

    def __init__(self, c, h, dt, scheme, npml=0, allow_unstable=False):
        if scheme not in TIME_SCHEMES:
            raise ValueError("unknown scheme %r" % (scheme,))
        self.c, self.h, self.dt = np.asarray(c, float), float(h), float(dt)
        self.scheme, self.npml = scheme, int(npml)
        if self.c.ndim != 2 or not self.c.size:
            raise ValueError("speed map must be a nonempty two-dimensional array")
        if not (0 <= 2 * self.npml < min(self.c.shape)):
            raise ValueError("the absorbing layer must leave an interior on both axes")
        self.shape = self.c.shape
        s = (self.c * self.dt / self.h) ** 2
        if s.max() > COURANT2_LIMIT[scheme] and not allow_unstable:
            raise ValueError("(c dt/h)^2 = %.4f exceeds the %s limit %.4f"
                             % (s.max(), scheme, COURANT2_LIMIT[scheme]))
        # Edge values continue into the ghost layers (the field there is zero).
        self.s = np.ascontiguousarray(np.pad(s, 2, mode="edge"))
        nx, ny = self.shape
        cmax = float(self.c.max())
        self.zx, self.zxf = (dt * z for z in _damping(nx, self.npml, h, cmax))
        self.zy, self.zyf = (dt * z for z in _damping(ny, self.npml, h, cmax))
        self.reset()

    def reset(self, u=None, u_prev=None):
        pad = tuple(n + 4 for n in self.shape)
        self.u, self.v = np.zeros(pad), np.zeros(pad)
        if u is not None:
            self.u[2:-2, 2:-2] = u
        if u_prev is not None:
            self.v[2:-2, 2:-2] = u_prev
        self.px, self.py, self.qy = np.zeros((2,) + pad), np.zeros((2,) + pad), np.zeros(pad)

    def _index(self, nodes):
        nodes = np.asarray(nodes, dtype=ctypes.c_long).reshape(-1, 2)
        if np.any(nodes < 0) or np.any(nodes >= self.shape):
            raise ValueError("source and receiver nodes must lie on the physical grid")
        return np.ascontiguousarray((nodes[:, 0] + 2) * (self.shape[1] + 4) + nodes[:, 1] + 2)

    def run(self, nsteps, sources=(), signals=None, receivers=(), window=None):
        """Advance nsteps.

        signals[t, m] is the line-source strength at step t for sources[m]; the
        discrete delta 1/h^2 is applied internally.  Returns (traces, energy):
        the field at the receivers after each step and sum_t u^2 over ``window``
        = (i0, i1, j0, j1).
        """
        lib = kernel()
        if lib is None:
            raise RuntimeError("a C compiler is needed for WaveSolver.run; see step_numpy")
        src, rec = self._index(sources), self._index(receivers)
        sig = np.ascontiguousarray(np.zeros((nsteps, len(src))) if signals is None else signals, dtype=float)
        if sig.shape != (nsteps, len(src)):
            raise ValueError("signals must have shape (nsteps, nsources)")
        trace = np.zeros((nsteps, len(rec)))
        win = np.array(window if window is not None else (0, 0, 0, 0), dtype=ctypes.c_long)
        if win.shape != (4,) or not (0 <= win[0] <= win[1] <= self.shape[0]
                                     and 0 <= win[2] <= win[3] <= self.shape[1]):
            raise ValueError("energy window must lie on the physical grid")
        energy = np.zeros((win[1] - win[0], win[3] - win[2]))

        def d(a):
            return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

        def n(a):
            return a.ctypes.data_as(ctypes.POINTER(ctypes.c_long))
        rc = lib.wave_run(self.shape[0], self.shape[1], self.npml, nsteps,
                          TIME_SCHEMES.index(self.scheme), d(self.u), d(self.v), d(self.s),
                          d(self.zx), d(self.zy), d(self.zxf), d(self.zyf), d(self.px), d(self.py), d(self.qy),
                          len(src), n(src), d(sig), len(rec), n(rec), d(trace), n(win),
                          d(energy) if window is not None else None)
        if rc:
            raise MemoryError("wave_run")
        if nsteps % 2:
            self.u, self.v = self.v, self.u
        return trace, energy

    @property
    def field(self):
        return self.u[2:-2, 2:-2]

    @property
    def previous(self):
        return self.v[2:-2, 2:-2]


def spatial_operator(u, s, scheme):
    """s L [u] (leapfrog) or s L [u + (s - 1)/12 L u] (modified equation)."""
    if scheme == "9pt-D4-LW":
        # One extra layer so that the outer Laplacian sees the inner one outside.
        p, sp_ = np.pad(u, 1), np.pad(s, 1, mode="edge")
        w = p + (sp_ - 1.0) / 12.0 * laplacian(p, scheme)
        return s * laplacian(w, scheme)[1:-1, 1:-1]
    return s * laplacian(u, scheme)


def step_numpy(u, u_prev, s, scheme, source=0.0):
    """One PML-free step; reference implementation of the kernel's interior."""
    return 2.0 * u - u_prev + spatial_operator(u, s, scheme) + s * source


# -- carrier demodulation ----------------------------------------------------
def demodulated_second_difference(psi_next, psi, psi_prev, w):
    """e^{i w t} times the second time difference of e^{-i w t} Psi_t.

    Exact identity, with the first-order drift term written out:

        cos w (P+ - 2 P + P-)  -  i sin w (P+ - P-)  -  2 (1 - cos w) P
    """
    return (np.cos(w) * (psi_next - 2.0 * psi + psi_prev)
            - 1j * np.sin(w) * (psi_next - psi_prev)
            - 2.0 * (1.0 - np.cos(w)) * psi)


def envelope_step(psi, psi_prev, s, scheme, w, source=0.0):
    """Exact demodulated step: the recurrence above solved for Psi_{t+1}.

    This is a change of variables, u_t = e^{-i w t} Psi_t, of ``step_numpy``.  It
    therefore has the same time-step limit and does not by itself save work.
    """
    rhs = spatial_operator(psi, s, scheme) + s * source + 2.0 * psi
    return np.exp(1j * w) * (rhs - np.exp(1j * w) * psi_prev)


class ImplicitEnvelope:
    """Envelope equation with a step T that may exceed the carrier period.

    (P+ - 2P + P-)/T^2 - i w0 (P+ - P-)/T = (c^2 Lap + w0^2)(P+ + 2P + P-)/4 + c^2 S

    Unconditionally stable; its steady state is the discrete Helmholtz solution.
    One sparse factorisation, then one solve per step.  A sponge absorbs at the
    boundary.  ``drift=False`` deletes the -i w0 term, as a negative control.
    """

    def __init__(self, c, h, omega0, T, scheme="9pt-D4", sponge=0, drift=True):
        import scipy.sparse as sp
        import scipy.sparse.linalg as spla
        from .helmholtz import nested_dissection
        nx, ny = c.shape

        def second(n):
            return sp.diags([np.ones(n - 1), -2.0 * np.ones(n), np.ones(n - 1)], [-1, 0, 1])
        Dx, Dy = second(nx), second(ny)
        L = sp.kron(Dx, sp.identity(ny)) + sp.kron(sp.identity(nx), Dy)
        if scheme != "5pt":
            L = L + sp.kron(Dx, Dy) / 6.0

        def ramp(n):
            x = np.arange(n) + 0.5
            return np.maximum(0.0, np.maximum(sponge - x, x - (n - sponge))) / max(sponge, 1)
        depth = np.maximum(ramp(nx)[:, None], ramp(ny)[None, :])
        sigma = 0.6 * omega0 * depth.ravel() ** 2
        c2 = c.ravel() ** 2
        one = sp.identity(c2.size)
        H = sp.diags(c2 / h ** 2) @ L + sp.diags(omega0 ** 2 + 1j * omega0 * sigma)
        a = 1.0 / T ** 2
        # u_t = e^{-i w0 t} (P_t - i w0 P), so damping sigma u_t adds sigma P_t here.
        b = sp.diags((-1j * omega0 if drift else 0.0) / T + sigma / (2.0 * T))
        self.plus = (a * one + b - 0.25 * H).tocsc()
        self.zero = (2.0 * a * one + 0.5 * H).tocsr()
        self.minus = (-a * one + b + 0.25 * H).tocsr()
        self.c2, self.shape = c2, c.shape
        self.perm = nested_dissection(nx, ny)
        self._splu = lambda A: spla.splu(
            A.tocsr()[self.perm][:, self.perm].tocsc(), permc_spec="NATURAL",
            diag_pivot_thresh=0.0, options=dict(SymmetricMode=True))
        self.H, self.lu = H, None
        self.p = np.zeros(c2.size, complex)
        self.q = np.zeros(c2.size, complex)

    def step(self, source):
        """Advance by T; ``source`` is the envelope of S at the current time."""
        if self.lu is None:
            self.lu = self._splu(self.plus)
        b = self.zero @ self.p + self.minus @ self.q + self.c2 * np.asarray(source).ravel()
        new = np.empty_like(self.p)
        new[self.perm] = self.lu.solve(b[self.perm])
        self.p, self.q = new, self.p
        return self.p.reshape(self.shape)

    def steady_state(self, source):
        """The fixed point for a constant envelope source: one Helmholtz solve."""
        b = -self.c2 * np.asarray(source).ravel()
        x = np.empty_like(self.p)
        x[self.perm] = self._splu(self.H).solve(b[self.perm])
        return x.reshape(self.shape)


def steps_for(duration, dt):
    return int(ceil(duration / dt - 1e-9))


def courant_dt(scheme, h, cmax, safety):
    """dt with (cmax dt/h) = safety * stability limit."""
    return safety * sqrt(COURANT2_LIMIT[scheme]) * h / cmax
