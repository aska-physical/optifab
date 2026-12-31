"""Phased-array focusing through layered soft tissue, speeds 1450-1620 m/s.

Units: mm and microseconds, so speeds are in mm/us.  A grid with ``ppw`` points per
reference wavelength (1.54 mm at 1 MHz) has nodes at every multiple of the half-
wavelength element pitch for even ``ppw``, so elements and targets sit exactly on
nodes of every grid.  Axis 0 is depth z, axis 1 is lateral x.
"""
import numpy as np

from .td_wave import WaveSolver, courant_dt, steps_for

F0 = 1.0                                     # MHz
C_REF, C_FAT, C_MUSCLE, C_INCLUSION = 1.54, 1.45, 1.58, 1.62
C_MAX = C_INCLUSION
WAVELENGTH = C_REF / F0
PITCH = WAVELENGTH / 2.0
N_ELEMENTS = 64
TARGETS = {"axial": (32, 65), "steered": (59, 59)}      # (x, z) in pitches
SAFETY = 0.98
MARGIN_X, DEPTH, HEAD = 16, 80, 3                       # pitches around the array
PML = 4                                                 # pitches


class Scene:
    def __init__(self, ppw, scheme, edge=0.4, homogeneous=False):
        if ppw % 2:
            raise ValueError("ppw must be even")
        self.ppw, self.scheme, self.cpp = ppw, scheme, ppw // 2
        self.h = PITCH / self.cpp
        self.npml = PML * self.cpp
        nz = (HEAD + DEPTH + 2 * PML) * self.cpp + 1
        nx = (N_ELEMENTS - 1 + 2 * MARGIN_X + 2 * PML) * self.cpp + 1
        self.z = (np.arange(nz) - (HEAD + PML) * self.cpp) * self.h
        self.x = (np.arange(nx) - (MARGIN_X + PML) * self.cpp) * self.h
        self.c = np.full((nz, nx), C_REF) if homogeneous else self._tissue(edge)
        self.dt = courant_dt(scheme, self.h, C_MAX, SAFETY)
        self.solver = WaveSolver(self.c, self.h, self.dt, scheme, self.npml)

    def _tissue(self, edge):
        """Fat, muscle, then parenchyma with one fast inclusion; wavy interfaces."""
        z, x = self.z[:, None], self.x[None, :]
        i1 = 9.0 + 1.6 * np.sin(2 * np.pi * x / 17.0 + 0.6) + 0.9 * np.sin(2 * np.pi * x / 7.3)
        i2 = 19.0 + 1.8 * np.sin(2 * np.pi * x / 23.0 + 2.0) + 0.8 * np.sin(2 * np.pi * x / 9.1 + 1.0)

        def step(d):
            return (d > 0).astype(float) if edge <= 0 else 0.5 * (1.0 + np.tanh(d / edge))
        c = C_FAT + (C_MUSCLE - C_FAT) * step(z - i1) + (C_REF - C_MUSCLE) * step(z - i2)
        r = np.hypot((x - 32.0) / 7.0, (z - 29.0) / 4.5)
        return c + (C_INCLUSION - c) * step((1.0 - r) * 4.5)

    def node(self, x_pitch, z_pitch):
        return ((HEAD + PML + z_pitch) * self.cpp, (MARGIN_X + PML + x_pitch) * self.cpp)

    @property
    def elements(self):
        return [self.node(m, 0) for m in range(N_ELEMENTS)]

    def element_phases(self, target):
        """Phase at F0 of the field at each element due to a source at the target."""
        n = steps_for(60.0, self.dt)          # longest path 44, pulse centre 4, tail 12
        t = np.arange(n) * self.dt
        sig = burst(t - 4.0)[:, None]
        self.solver.reset()
        trace, _ = self.solver.run(n, [self.node(*TARGETS[target])], sig, self.elements)
        tn = (np.arange(n) + 1) * self.dt
        return np.unwrap(np.angle((np.exp(2j * np.pi * F0 * tn)[:, None] * trace).sum(0)))

    def transmit(self, delays, target, half=(8.0, 14.0)):
        """Fire the array; returns (z, x, sum u^2 dt) in a window round the target."""
        n = steps_for(62.0, self.dt)
        t = np.arange(n) * self.dt
        sig = burst(t[:, None] - 4.0 - (delays - delays.min())[None, :])
        i, j = self.node(*TARGETS[target])
        a, b = int(half[0] / self.h), int(half[1] / self.h)
        self.solver.reset()
        _, e = self.solver.run(n, self.elements, sig, (), (i - a, i + a + 1, j - b, j + b + 1))
        return self.z[i - a:i + a + 1], self.x[j - b:j + b + 1], e * self.dt


def burst(t, width=2.0):
    return np.sin(2 * np.pi * F0 * t) * np.exp(-(t / width) ** 2)


def delays_from_phases(phases):
    """Time reversal: the element whose path is longest fires first."""
    return -phases / (2 * np.pi * F0)


def geometric_delays(target):
    x, z = (v * PITCH for v in TARGETS[target])
    return -np.hypot(np.arange(N_ELEMENTS) * PITCH - x, z) / C_REF


def focus_metrics(z, x, energy, target):
    """Peak position, energy at the target, and lateral cut through the peak."""
    from scipy.ndimage import map_coordinates
    tx, tz = (v * PITCH for v in TARGETS[target])
    h = x[1] - x[0]
    i, j = np.unravel_index(np.argmax(energy), energy.shape)

    def vertex(a, b, c):
        return 0.5 * (a - c) / (a - 2 * b + c)
    pi = i + (vertex(*energy[i - 1:i + 2, j]) if 0 < i < energy.shape[0] - 1 else 0.0)
    pj = j + (vertex(*energy[i, j - 1:j + 2]) if 0 < j < energy.shape[1] - 1 else 0.0)
    zp, xp = z[0] + pi * h, x[0] + pj * h
    # Lateral cut: perpendicular to the line from the array centre to the target.
    d = np.array([tz, tx - 31.5 * PITCH])
    d /= np.hypot(*d)
    s = np.arange(-11.0, 11.0 + 1e-9, 0.05)
    cut = map_coordinates(energy, [pi - s * d[1] / h, pj + s * d[0] / h], order=3)
    cut = cut / cut.max()
    m = int(np.argmax(cut))
    lo, hi = m, m
    while lo > 0 and (cut[lo - 1] < cut[lo] or cut[lo] > 0.25):
        lo -= 1
    while hi < cut.size - 1 and (cut[hi + 1] < cut[hi] or cut[hi] > 0.25):
        hi += 1
    side = max(cut[:lo].max(initial=0.0), cut[hi + 1:].max(initial=0.0))
    return dict(peak_x=float(xp), peak_z=float(zp), offset=float(np.hypot(xp - tx, zp - tz)),
                lateral_offset=float((xp - tx) * d[0] - (zp - tz) * d[1]),
                peak=float(energy.max()),
                at_target=float(energy[energy.shape[0] // 2, energy.shape[1] // 2]),
                sidelobe_db=float(10 * np.log10(max(side, 1e-12))),
                width=float((cut > 0.5).sum() * 0.05))
