"""Two-dimensional silicon/oxide device model and density-based adjoint design.

Everything physical is expressed in units of  a = lambda_Si / 2 = 222.8 nm, which
is also the waveguide width (single mode for E perpendicular to the plane).  A
grid with ``ppw`` points per wavelength *in silicon* has ppw/2 cells per a, so all
material boundaries fall on cell faces on every grid used here.

Domain 21a x 21a:  PML 2a | margin 3a | design 11a | margin 3a | PML 2a.
Refining by r replaces every coarse cell by r x r cells of the same permittivity,
so a coarse design and its refined copy are the same physical structure.
"""
from math import cos, pi, sqrt, tan

import numpy as np
import scipy.sparse as sp

from .helmholtz import HelmholtzSolver

WAVELENGTH_UM = 1.55
EPS_SI = 12.1
EPS_OX = 2.07
K0 = 2.0 * pi / WAVELENGTH_UM
UNIT_UM = WAVELENGTH_UM / sqrt(EPS_SI) / 2.0

N_UNITS, PML_UNITS, DESIGN_LO, DESIGN_HI = 21, 2, 5, 16
CENTRE = (10, 11)                       # input guide and bend output
SPLIT_LOWER, SPLIT_UPPER = (7, 8), (13, 14)
DEVICES = ("bend", "splitter")


def slab_mode(k0=K0, width=UNIT_UM):
    """Fundamental even mode: (beta, kappa, gamma) of the symmetric slab."""
    from scipy.optimize import brentq
    v2 = k0 * k0 * (EPS_SI - EPS_OX)
    top = min(pi / width, sqrt(v2)) * (1.0 - 1e-12)
    kappa = brentq(lambda q: q * tan(q * width / 2.0) - sqrt(max(v2 - q * q, 0.0)),
                   1e-9, top, xtol=1e-14)
    return sqrt(k0 * k0 * EPS_SI - kappa ** 2), kappa, sqrt(v2 - kappa ** 2)


def mode_profile(y, centre, k0=K0):
    _, kappa, gamma = slab_mode(k0)
    d, w = np.abs(y - centre), UNIT_UM / 2.0
    return np.where(d <= w, np.cos(kappa * np.minimum(d, w)),
                    cos(kappa * w) * np.exp(-gamma * np.maximum(d - w, 0.0)))


class Device:
    """Grid, ports and solver for one device at one resolution."""

    def __init__(self, name, ppw, scheme, refine=1, k0=K0):
        if name not in DEVICES + ("straight",):
            raise ValueError(name)
        if ppw % 2:
            raise ValueError("ppw must be even")
        self.name, self.ppw, self.refine, self.k0 = name, ppw, refine, k0
        self.cpu = ppw // 2                        # coarse cells per unit a
        self.nc = N_UNITS * self.cpu               # coarse cells per side
        self.n = self.nc * refine
        self.h = UNIT_UM / (self.cpu * refine)
        self.npml = PML_UNITS * self.cpu * refine
        self.solver = HelmholtzSolver((self.n, self.n), self.h, k0, self.npml, scheme)
        self.y = (np.arange(self.n) + 0.5) * self.h
        src, out = PML_UNITS * self.cpu + 2, self.nc - PML_UNITS * self.cpu - 3
        self.current = np.zeros((self.n, self.n))
        self.current[self._slab(src)] = self._profile(CENTRE) / (self.h * refine)
        self.ports = []
        if name == "bend":
            self.ports.append(self._port(out, CENTRE, vertical=True))
        elif name == "splitter":
            self.ports += [self._port(out, SPLIT_LOWER), self._port(out, SPLIT_UPPER)]
        else:
            self.ports.append(self._port(out, CENTRE))

    def _slab(self, column):
        return slice(column * self.refine, (column + 1) * self.refine)

    def _profile(self, span):
        return mode_profile(self.y, 0.5 * (span[0] + span[1]) * UNIT_UM, self.k0)

    def _port(self, column, span, vertical=False):
        c = np.zeros((self.n, self.n))
        c[self._slab(column)] = self._profile(span) * self.h / self.refine
        return c.T if vertical else c

    # -- geometry (coarse cells) -------------------------------------------
    def background(self):
        """Density (1 = silicon) of the fixed waveguides on the coarse grid."""
        u = self.cpu
        rho = np.zeros((self.nc, self.nc))
        lo, hi = DESIGN_LO * u, DESIGN_HI * u

        def span(s):
            return slice(s[0] * u, s[1] * u)
        if self.name == "straight":
            rho[:, span(CENTRE)] = 1.0
            return rho
        rho[:lo, span(CENTRE)] = 1.0
        if self.name == "bend":
            rho[span(CENTRE), hi:] = 1.0
        else:
            rho[hi:, span(SPLIT_LOWER)] = 1.0
            rho[hi:, span(SPLIT_UPPER)] = 1.0
        return rho

    @property
    def design_slice(self):
        s = slice(DESIGN_LO * self.cpu, DESIGN_HI * self.cpu)
        return s, s

    def permittivity(self, density):
        """Fine-grid permittivity from a coarse-grid density of the design region."""
        rho = self.background()
        if density is not None:
            rho[self.design_slice] = density
        eps = EPS_OX + (EPS_SI - EPS_OX) * rho
        return np.repeat(np.repeat(eps, self.refine, 0), self.refine, 1)

    # -- physics -----------------------------------------------------------
    def amplitudes(self, density):
        eps = self.permittivity(density)
        self.E = self.solver.field(eps, self.current)
        return np.array([(c * self.E).sum() for c in self.ports])

    def transmission(self, density, p_ref):
        """Power in each output guide's fundamental mode / power launched."""
        return np.abs(self.amplitudes(density)) ** 2 / p_ref

    def transmission_and_gradient(self, density, p_ref):
        """Total transmission and its exact gradient w.r.t. the coarse density."""
        if self.refine != 1:
            raise ValueError("design is done on the unrefined grid")
        amps = self.amplitudes(density)
        dJ = sum(np.conj(a) * c for a, c in zip(amps, self.ports)) / p_ref
        g = self.solver.permittivity_gradient(self.permittivity(density), self.E, dJ)
        return float((np.abs(amps) ** 2).sum() / p_ref), g[self.design_slice] * (EPS_SI - EPS_OX)


def reference_power(ppw, scheme, refine=1, k0=K0):
    """|amplitude|^2 through a straight guide on the same grid with the same source."""
    return float(np.abs(Device("straight", ppw, scheme, refine, k0).amplitudes(None)[0]) ** 2)


# -- manufacturability filter -------------------------------------------------
class FilterProject:
    """Cone blur of physical radius a/2 (111 nm), then a smoothed-step projection."""

    def __init__(self, device, radius_um=UNIT_UM / 2.0):
        n = device.nc
        r = radius_um / device.h
        m = int(np.ceil(r))
        offs = [(i, j, r - np.hypot(i, j)) for i in range(-m, m + 1)
                for j in range(-m, m + 1) if np.hypot(i, j) < r]
        total = sum(o[2] for o in offs)
        rows, cols, vals = [], [], []
        s = device.design_slice[0]
        idx = np.arange(n * n).reshape(n, n)
        self.shape = (s.stop - s.start,) * 2
        for i, j, w in offs:
            rows.append(np.arange(self.shape[0] ** 2))
            cols.append(idx[s.start + i:s.stop + i, s.start + j:s.stop + j].ravel())
            vals.append(np.full(self.shape[0] ** 2, w / total))
        full = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                             shape=(self.shape[0] ** 2, n * n))
        fixed = device.background()
        fixed[device.design_slice] = 0.0
        self.offset = full @ fixed.ravel()
        self.W = full[:, idx[device.design_slice].ravel()].tocsr()
        self.symmetric = device.name == "splitter"

    def forward(self, x, beta, eta=0.5):
        x = x.reshape(self.shape)
        if self.symmetric:
            x = 0.5 * (x + x[:, ::-1])
        blurred = self.W @ x.ravel() + self.offset
        t0, t1 = np.tanh(beta * eta), np.tanh(beta * (1.0 - eta))
        self.slope = beta / np.cosh(beta * (blurred - eta)) ** 2 / (t0 + t1)
        return ((t0 + np.tanh(beta * (blurred - eta))) / (t0 + t1)).reshape(self.shape)

    def backward(self, g):
        gx = (self.W.T @ (g.ravel() * self.slope)).reshape(self.shape)
        return 0.5 * (gx + gx[:, ::-1]) if self.symmetric else gx


# (projection steepness, weight of the grey-material penalty mean(4 rho (1 - rho)))
STAGES = ((4.0, 0.0), (8.0, 0.0), (16.0, 0.05), (32.0, 0.1), (64.0, 0.2))


def initial_density(device, seed):
    """0.5 plus a smooth random field defined in physical coordinates."""
    rng = np.random.default_rng(seed)
    n = (DESIGN_HI - DESIGN_LO) * device.cpu
    t = (np.arange(n) + 0.5) / n
    x = np.zeros((n, n))
    for p in range(6):
        for q in range(6):
            x += rng.standard_normal() * np.outer(np.cos(pi * p * t), np.cos(pi * q * t)) / (1 + p + q)
    return np.clip(0.5 + 0.15 * x / np.abs(x).max(), 0.0, 1.0)


def design(name, ppw, scheme, seed, evals_per_stage=18, stages=STAGES):
    """Maximise total transmission with bounded L-BFGS and beta continuation.

    The budget is a fixed number of field+adjoint evaluations per stage, equal for
    every scheme.  Returns the projected density, rounded to 8 bits so that the
    stored structure is exactly the evaluated one, and the transmission history.
    """
    from scipy.optimize import minimize
    dev = Device(name, ppw, scheme)
    p_ref = reference_power(ppw, scheme)
    filt = FilterProject(dev)
    x = initial_density(dev, seed).ravel()
    history = []
    for beta, weight in stages:
        best = [np.inf, x]
        count = [0]

        class _Budget(Exception):
            pass

        def f(v):
            if count[0] >= evals_per_stage:
                raise _Budget
            count[0] += 1
            rho = filt.forward(v, beta)
            T, g = dev.transmission_and_gradient(rho, p_ref)
            history.append(T)
            cost = weight * float(np.mean(4.0 * rho * (1.0 - rho))) - T
            if cost < best[0]:
                best[:] = [cost, v.copy()]
            return cost, filt.backward(weight * 4.0 * (1.0 - 2.0 * rho) / rho.size - g).ravel()
        try:
            minimize(f, x, jac=True, method="L-BFGS-B", bounds=[(0.0, 1.0)] * x.size,
                     options=dict(maxiter=10 ** 6, maxfun=10 ** 6, maxcor=20, ftol=0.0, gtol=0.0))
        except _Budget:
            pass
        x = best[1]
    rho = filt.forward(x, stages[-1][0])
    return np.rint(255.0 * np.clip(rho, 0.0, 1.0)) / 255.0, np.array(history)


def to_db(t):
    return 10.0 * np.log10(np.maximum(t, 1e-300))
