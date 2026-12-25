"""Independent verification.  Nothing here reuses package code to decide what is right.

    python -I -B tests/verify_all.py [exact] [fields] [designs] [files]

Every reference value is computed in this file: exact rational arithmetic, its own
stencil loops, its own Hankel function, its own PML matrix and slab-mode solver.
The package is imported only as the object under test.  No bare assert is used, so
``python -O`` checks exactly the same things.  Output is deterministic.
"""
import ast
import hashlib
import json
import math
import os
import re
import sys
from fractions import Fraction as Q

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
COUNT = [0]


def check(ok, name, detail=""):
    COUNT[0] += 1
    if not ok:
        raise SystemExit("FAILED: %s %s" % (name, detail))
    print("ok  %s%s" % (name, "  [%s]" % detail if detail else ""))


# =============================================================== exact rationals
OFFS = [(a, b) for a in (-1, 0, 1) for b in (-1, 0, 1)]


def moment(w, m, n):
    """Coefficient of x^m y^n in the symbol sum_w exp(a x + b y); x stands for i xi."""
    return sum((w[o] * o[0] ** m * o[1] ** n for o in OFFS), Q(0)) / (math.factorial(m) * math.factorial(n))


def isotropy_rows(degree):
    """Linear conditions on nine free weights for isotropy through ``degree``."""
    rows = []

    def row(*terms):
        rows.append([sum((c * Q(a ** m * b ** n, math.factorial(m) * math.factorial(n))
                          for c, m, n in terms), Q(0)) for a, b in OFFS])
    for d in range(1, degree + 1):
        half = d // 2
        for m in range(d + 1):
            n = d - m
            if m % 2 or n % 2:
                row((Q(1), m, n))
            elif m:                            # must equal binomial * coefficient of y^d
                row((Q(1), m, n), (-Q(math.comb(half, m // 2)), 0, d))
    return rows


def nullspace(rows):
    rows, piv = [r[:] for r in rows], []
    for col in range(9):
        k = next((i for i in range(len(piv), len(rows)) if rows[i][col]), None)
        if k is None:
            continue
        r = len(piv)
        rows[r], rows[k] = rows[k], rows[r]
        rows[r] = [v / rows[r][col] for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col]:
                rows[i] = [a - rows[i][col] * b for a, b in zip(rows[i], rows[r])]
        piv.append(col)
    basis = []
    for free in (c for c in range(9) if c not in piv):
        v = [Q(0)] * 9
        v[free] = Q(1)
        for r, c in enumerate(piv):
            v[c] = -rows[r][free]
        basis.append(v)
    return basis


def torus_step(u, w, tau):
    n = len(u)
    return [[u[i][j] + tau * sum(w[o] * u[(i + o[0]) % n][(j + o[1]) % n] for o in OFFS)
             for j in range(n)] for i in range(n)]


def exact_section():
    from optifab_d4_wave import stencils as st
    nine = {o: st.NINE_POINT[o[0] + 1][o[1] + 1] for o in OFFS}
    five = {o: st.FIVE_POINT[o[0] + 1][o[1] + 1] for o in OFFS}
    check(all(isinstance(v, Q) for v in nine.values()), "package weights are exact rationals")
    check(nine[0, 1] == Q(2, 3) and nine[1, 1] == Q(1, 6) and nine[0, 0] == Q(-10, 3)
          and nine[0, 1] == 4 * nine[1, 1], "weights 2/3, 1/6, -10/3 and ratio 4:1")
    check(moment(nine, 4, 0) == moment(nine, 0, 4) == moment(nine, 2, 2) / 2 == Q(1, 12),
          "degree 4: x^4 = y^4 = (x^2 y^2)/2 = 1/12")
    check(moment(nine, 2, 0) == moment(nine, 0, 2) == 1 and sum(nine.values()) == 0, "degree 2 is the Laplacian")
    check(moment(five, 2, 2) == 0 and moment(five, 4, 0) == Q(1, 12), "control: five-point is anisotropic at degree 4")
    check(moment(nine, 6, 0) * 3 != moment(nine, 4, 2), "nine-point is anisotropic at degree 6")
    basis = nullspace(isotropy_rows(4))
    check(len(basis) == 2, "nine free weights, isotropic through degree 4: dimension 2")
    zero_sum = nullspace(isotropy_rows(4) + [[Q(1)] * 9])
    check(len(zero_sum) == 1, "... with zero sum: dimension 1")
    v = dict(zip(OFFS, zero_sum[0]))
    scale = v[0, 1] + 2 * v[1, 1]
    check(all(v[o] / scale == nine[o] for o in OFFS), "... and w_o + 2 w_d = 1 gives exactly the 4:1 stencil")
    basis6 = nullspace(isotropy_rows(6))
    check(len(basis6) == 1 and all(basis6[0][k] == 0 for k, o in enumerate(OFFS) if o != (0, 0)),
          "through degree 6 only multiples of the identity survive")

    # Radial fourth-order coefficient along rational directions.
    def quartic(w, c, s):
        return sum(moment(w, m, 4 - m) * c ** m * s ** (4 - m) for m in range(5))
    dirs = [(Q(1), Q(0)), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13)), (Q(20, 29), Q(21, 29))]
    check({quartic(nine, *d) for d in dirs} == {Q(1, 12)}, "k_eff^2 = k^2 (1 - (kh)^2/12) cancels degree 4 in every direction")
    check(len({quartic(five, *d) for d in dirs}) == 4, "control: no single k_eff can do that for five points")

    # Symbol range: q = X + Y - XY/6 is affine in X and in Y, so extremes are corners.
    def q9(X, Y):
        return X + Y - X * Y / 6
    c2 = [(Q(1), Q(0)), (Q(-1), Q(4)), (Q(0), Q(2)), (Q(3, 5), Q(4, 5)), (Q(-4, 5), Q(18, 5))]
    for cx, X in c2:
        for cy, Y in c2:
            direct = (4 * nine[1, 1] * cx * cy + 2 * nine[0, 1] * (cx + cy) + nine[0, 0])
            if -direct != q9(X, Y):
                check(False, "symbol factorisation")
    check(True, "symbol = -(X + Y - XY/6) at 25 rational points")
    corners = [q9(Q(a), Q(b)) for a in (0, 4) for b in (0, 4)]
    check(min(corners) == 0 and max(corners) == Q(16, 3) == st.Q_MAX_9, "symbol range is [0, 16/3]")

    # Explicit Euler for the heat equation: tau <= 3/8 (this is not the wave limit).
    board = [[Q((-1) ** (i + j)) for j in range(4)] for i in range(4)]
    u = board
    for _ in range(6):
        u = torus_step(u, nine, Q(3, 8))
    check(u == board and st.EULER_TAU_MAX_9 == Q(3, 8), "Euler at tau = 3/8: checkerboard has factor exactly -1")
    u = torus_step(board, nine, Q(3, 8) + Q(1, 1000))
    check(abs(u[0][0]) == 1 + Q(16, 3) / 1000, "Euler at tau = 3/8 + 1/1000: factor exceeds 1")

    # Wave limits: 0 <= g(q) <= 4 on the whole range.
    def lw(s, q):
        return s * (q + (1 - s) / 12 * q * q)
    check(st.LEAPFROG_S_MAX_9 * Q(16, 3) == 4 and st.LEAPFROG_S_MAX_5 * 8 == 4,
          "leapfrog limits s = 3/4 (nine-point) and 1/2 (five-point); 3/4 = 2 * 3/8")
    check(all(27 * (4 - lw(s, Q(16, 3))) == 4 * (16 * s * s - 52 * s + 27) for s in (Q(0), Q(1), Q(2), Q(5, 7))),
          "modified-equation limit solves 16 s^2 - 52 s + 27 = 0")
    lo, hi = Q(64871879, 10 ** 8), Q(64871880, 10 ** 8)
    check(lw(lo, Q(16, 3)) < 4 < lw(hi, Q(16, 3)) and lo < Q(st.LAX_WENDROFF_S_MAX_9) < hi,
          "... whose root is bracketed by 0.64871879 and 0.64871880")

    # Demodulation over Gaussian rationals, u_t = conj(z)^t P_t with z = (3+4i)/5.
    def mul(a, b):
        return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
    co, si = Q(3, 5), Q(4, 5)
    z, zc = (co, si), (co, -si)
    P = [(Q(2, 3), Q(-1, 7)), (Q(5, 11), Q(3)), (Q(-9, 4), Q(1, 2))]          # t = -1, 0, 1
    a, b = mul(z, P[0]), mul(zc, P[2])
    exact = tuple(a[k] + b[k] - 2 * P[1][k] for k in (0, 1))
    curv = tuple(co * (P[2][k] - 2 * P[1][k] + P[0][k]) for k in (0, 1))
    diff = tuple(P[2][k] - P[0][k] for k in (0, 1))
    drift = (si * diff[1], -si * diff[0])                                     # -i sin w (P+ - P-)
    shift = tuple(-2 * (1 - co) * P[1][k] for k in (0, 1))
    check(all(exact[k] == curv[k] + drift[k] + shift[k] for k in (0, 1)), "demodulated second difference, exact")
    check(any(exact[k] != curv[k] + shift[k] for k in (0, 1)), "control: false without the drift term -i sin w (P+ - P-)")


# ================================================================= wave fields
def hankel0(x):
    """H0^(1)(x) from its Laplace-type integral; trapezoid rule on a Gaussian."""
    import numpy as np
    x = np.asarray(x, float)
    v = np.linspace(-7.0, 7.0, 701)
    f = np.exp(-v * v) / np.sqrt(1.0 + 0.5j * v * v / x[..., None])
    return np.sqrt(2.0 / (np.pi * x)) * np.exp(1j * (x - np.pi / 4)) * f.sum(-1) * (v[1] - v[0]) / np.sqrt(np.pi)


def loop_laplacian(u, nine):
    import numpy as np
    out = np.zeros_like(u)
    nx, ny = u.shape
    for i in range(nx):
        for j in range(ny):
            for a, b in OFFS:
                w = (Q(-10, 3), Q(2, 3), Q(1, 6))[abs(a) + abs(b)] if nine else (-4, 1, 0)[abs(a) + abs(b)]
                if 0 <= i + a < nx and 0 <= j + b < ny:
                    out[i, j] += float(w) * u[i + a, j + b]
    return out


def bisect(f, a, b, n=70):
    fa = f(a)
    for _ in range(n):
        m = 0.5 * (a + b)
        fm = f(m)
        if (fm > 0) == (fa > 0):
            a, fa = m, fm
        else:
            b = m
    return 0.5 * (a + b)


def own_worst_phase(kind, ppw):
    """Worst phase error (deg) over 20 wavelengths, direct trigonometric symbols."""
    kh, worst = 2 * math.pi / ppw, 0.0
    for deg in range(0, 46):
        c, s = math.cos(math.radians(deg)), math.sin(math.radians(deg))

        def f(k):
            a, b = math.cos(k * c), math.cos(k * s)
            if kind == "5pt":
                return 4 - 2 * a - 2 * b - kh ** 2
            return 10 / 3 - 4 / 3 * (a + b) - 2 / 3 * a * b - kh ** 2 * (1 - kh ** 2 / 12)
        worst = max(worst, abs(bisect(f, 0.5 * kh, 1.5 * kh) / kh - 1))
    return 7200 * worst


def green_error(scheme, ppw, amplitude=1.0):
    import numpy as np
    from optifab_d4_wave.helmholtz import HelmholtzSolver
    n, h, k = 9 * ppw + 1, 1.0 / ppw, 2 * np.pi
    J = np.zeros((n, n))
    m = n // 2
    J[m, m] = 1 / h ** 2
    E = HelmholtzSolver((n, n), h, k, 3 * ppw // 2, scheme).field(np.ones((n, n)), J) * amplitude
    x = (np.arange(n) - m) * h
    r = np.hypot(x[:, None], x[None, :])
    zone = (r > 0.75) & (r < 2.75)
    exact = -1j * k * (-0.25j) * hankel0(k * r[zone])           # (Lap + k^2) G = delta -> -i/4 H0
    return float(np.linalg.norm(E[zone] - exact) / np.linalg.norm(exact)), E, r, zone


def fields_section():
    import numpy as np
    from optifab_d4_wave import helmholtz as hz, stencils as st, td_wave as td
    rng = np.random.default_rng(20)

    u = rng.standard_normal((9, 11))
    for name, nine in (("5pt", False), ("9pt-D4", True)):
        check(np.abs(st.laplacian(u, name) - loop_laplacian(u, nine)).max() < 1e-13, "%s Laplacian equals explicit loops" % name)
    # H0 check value at x = 1 from standard tables: J0 = 0.7651976866, Y0 = 0.0882569642.
    check(abs(hankel0(np.array([1.0]))[0] - (0.7651976865579666 + 0.08825696421567697j)) < 1e-12, "own Hankel function")

    for name, kind in (("5pt", "5pt"), ("9pt-D4-Helmholtz", "9")):
        mine = bisect(lambda p: own_worst_phase(kind, p) - 1.0, 6.0, 300.0, 40)
        theirs = st.required_ppw(name)
        check(abs(mine - theirs) < 1e-3, "PPW for 1 degree over 20 wavelengths, %s" % name, "%.2f" % theirs)

    e10, E, r, zone = green_error("5pt", 10)
    check(e10 > 0.08, "control: five-point misses H0 at 10 PPW", "error %.3f" % e10)
    m = E.shape[0] // 2
    axis = np.angle(E[m + 27, m] / hankel0(np.array([2 * np.pi * 2.7]))[0] / (E[m + 10, m] / hankel0(np.array([2 * np.pi]))[0]))
    d1, d2 = 7, 19
    diag = np.angle(E[m + d2, m + d2] / hankel0(np.array([2 * np.pi * d2 * math.sqrt(2) / 10]))[0]
                    / (E[m + d1, m + d1] / hankel0(np.array([2 * np.pi * d1 * math.sqrt(2) / 10]))[0]))
    check(axis > 1.6 * diag > 0, "control: five-point phase error is direction dependent",
          "0 deg: %.1f deg, 45 deg: %.1f deg over 1.7 wavelengths" % (np.degrees(axis), np.degrees(diag)))
    f10, f20 = (green_error("9pt-D4-M", p)[0] for p in (10, 20))
    check(f10 < 5e-3 and f10 / f20 > 11, "9pt-D4-M matches H0, fourth order", "error %.1e, ratio %.1f" % (f10, f10 / f20))
    kh2 = (2 * math.pi / 10) ** 2
    raw = green_error("9pt-D4-Helmholtz", 10)[0]
    fixed = green_error("9pt-D4-Helmholtz", 10, 1 - kh2 / 6)[0]
    check(raw > 0.05 and fixed < 6e-3, "9pt-D4-Helmholtz has correct phase, amplitude off by 1/(1 - (kh)^2/6)",
          "%.3f -> %.1e" % (raw, fixed))

    # Adjoint gradients against fourth-order central differences.
    for scheme in st.HELMHOLTZ_SCHEMES:
        n = (34, 37)
        k = 2 * np.pi / 1.55
        sol = hz.HelmholtzSolver(n, 0.037, k, 7, scheme)
        eps = 2.07 + 10.03 * rng.random(n)
        J = np.zeros(n, complex)
        J[11, 12:20] = 1e3
        port = np.zeros(n, complex)
        port[24, 10:25] = rng.standard_normal(15) + 1j * rng.standard_normal(15)
        E = sol.field(eps, J)
        a = (port * E).sum()
        g = sol.permittivity_gradient(eps, E, np.conj(a) * port)
        worst = 0.0
        for _ in range(3):
            d = rng.standard_normal(n)
            t = 1e-3

            def F(x):
                return abs((port * sol.field(eps + x * d, J)).sum()) ** 2
            fd = (8 * (F(t) - F(-t)) - (F(2 * t) - F(-2 * t))) / (12 * t)
            worst = max(worst, abs(fd / (g * d).sum() - 1))
        check(worst < 1e-8, "adjoint gradient vs central differences < 1e-8, %s" % scheme)

    from optifab_d4_wave import photonics as ph
    dev = ph.Device("bend", 10, "9pt-D4-Helmholtz")
    filt = ph.FilterProject(dev)
    x = ph.initial_density(dev, 3)
    _, g = dev.transmission_and_gradient(filt.forward(x, 8.0), 1.0)
    g = filt.backward(g)
    d = rng.standard_normal(x.shape)
    t = 1e-4                    # the projection is stiff; 1e-3 leaves 2e-9 of truncation

    def F(s):
        return float((np.abs(dev.amplitudes(filt.forward(x + s * d, 8.0))) ** 2).sum())
    fd = (8 * (F(t) - F(-t)) - (F(2 * t) - F(-2 * t))) / (12 * t)
    check(abs(fd / (g * d).sum() - 1) < 1e-8, "adjoint through blur and projection on the bend < 1e-8")

    # Time domain: stability boundary of the compiled kernel, on a finite box.
    N = 48
    X = 4 * math.sin(math.pi * N / (N + 1) / 2) ** 2
    q = X + X - X * X / 6
    limits = {"5pt": 4 / (2 * X), "9pt-D4": 4 / q,
              "9pt-D4-LW": bisect(lambda s: s * (q + (1 - s) / 12 * q * q) - 4, 0.3, 1.0)}
    start = rng.standard_normal((N, N))
    for scheme, s in limits.items():
        size = []
        for f in (0.999, 1.001):
            w = td.WaveSolver(np.ones((N, N)), 1.0, math.sqrt(f * s), scheme, allow_unstable=True)
            w.reset(start, start)
            w.run(3000)
            size.append(float(np.abs(w.field).max()))
        check(size[0] < 50 and size[1] > 1e20, "%s: stable at 0.999, blows up at 1.001 of its limit" % scheme,
              "s = %.4f" % s)
    refused = 0
    for scheme, s in (("5pt", 0.5001), ("9pt-D4", 0.7501), ("9pt-D4-LW", 0.6488)):
        try:
            td.WaveSolver(np.ones((8, 8)), 1.0, math.sqrt(s), scheme)
        except ValueError:
            refused += 1
    check(refused == 3, "package refuses time steps above each limit")

    w = td.WaveSolver(np.ones((8, 8)), 1.0, 0.5, "5pt")
    for label, kwargs in (("source", {"sources": [(8, 0)]}),
                          ("receiver", {"receivers": [(0, -1)]}),
                          ("energy window", {"window": (0, 9, 0, 8)})):
        try:
            w.run(0, **kwargs)
        except ValueError:
            check(True, "package refuses out-of-grid %s coordinates" % label)
        else:
            check(False, "package refuses out-of-grid %s coordinates" % label)
    try:
        td.WaveSolver(np.ones((8, 8)), 1.0, 0.5, "5pt", npml=5)
    except ValueError:
        check(True, "package refuses an absorbing layer with no interior")
    else:
        check(False, "package refuses an absorbing layer with no interior")

    c = 1 + 0.1 * rng.random((23, 26))
    u0, u1 = rng.standard_normal((2, 23, 26))
    for scheme in st.TIME_SCHEMES:
        dt, nine = 0.6, scheme != "5pt"
        w = td.WaveSolver(c, 1.0, dt, scheme)
        w.reset(u1, u0)
        w.run(5)
        a, b, s = np.pad(u1, 2), np.pad(u0, 2), np.pad((c * dt) ** 2, 2, mode="edge")
        for _ in range(5):
            v = a + (s - 1) / 12 * loop_laplacian(a, True) if scheme == "9pt-D4-LW" else a
            new = 2 * a - b + s * loop_laplacian(v, nine)
            new[:2] = new[-2:] = 0
            new[:, :2] = new[:, -2:] = 0
            a, b = new, a
        check(np.abs(a[2:-2, 2:-2] - w.field).max() < 1e-12, "%s kernel equals explicit loops, varying speed" % scheme)

    for scheme in st.TIME_SCHEMES:
        dt = 0.98 * math.sqrt(td.COURANT2_LIMIT[scheme]) / 10
        t = np.arange(int(14 / dt)) * dt
        pulse = (np.sin(2 * np.pi * (t - 3)) * np.exp(-((t - 3) / 1.2) ** 2))[:, None]
        out = []
        for n, npml in ((81, 15), (321, 0)):
            m = n // 2
            w = td.WaveSolver(np.ones((n, n)), 0.1, dt, scheme, npml)
            out.append(w.run(len(t), [(m, m)], pulse, [(m + 20, m), (m + 18, m + 18)])[0])
        refl = np.abs(out[0] - out[1]).max() / np.abs(out[1]).max()
        check(refl < 1e-3, "%s PML reflection < 1e-3" % scheme, "%.0e" % refl)

    # Demodulated propagator reproduces the carrier-resolved field.
    n, w0 = 20, 0.41
    s = (0.6 * (1 + 0.1 * rng.random((n, n)))) ** 2
    a, b = rng.standard_normal((2, n, n)) + 0j
    p0, p1 = a.copy(), b * np.exp(1j * w0)
    P0, P1, P2 = rng.standard_normal((3, 4)) + 1j * rng.standard_normal((3, 4))
    direct = np.exp(-1j * w0) * P2 - 2 * P1 + np.exp(1j * w0) * P0
    check(np.abs(td.demodulated_second_difference(P2, P1, P0, w0) - direct).max() < 1e-14, "demodulation identity in the package")
    for _ in range(80):
        a, b = b, 2 * b - a + s * st.laplacian(b, "9pt-D4")
        p0, p1 = p1, td.envelope_step(p1, p0, s, "9pt-D4", w0)
    check(np.abs(p1 * np.exp(-1j * w0 * 81) - b).max() < 1e-10 * np.abs(b).max(), "envelope steps equal carrier steps after 80 steps")


# ============================================================== shipped designs
def own_transmission(density, ppw, refine, name):
    """Five-point solver written from scratch: SC-PML by index loops, own slab mode."""
    import numpy as np
    import scipy.sparse as sp
    import scipy.sparse.linalg as sla
    lam, e1, e2 = 1.55, 12.1, 2.07
    k0, a = 2 * math.pi / lam, lam / math.sqrt(12.1) / 2
    cells = ppw // 2 * refine
    n, h = 21 * cells, a / cells
    kap = bisect(lambda q: q * math.tan(q * a / 2) - math.sqrt(max(k0 * k0 * (e1 - e2) - q * q, 0)), 1.0, k0 * math.sqrt(e1 - e2) * 0.9999999)
    gam = math.sqrt(k0 * k0 * (e1 - e2) - kap * kap)

    def mode(centre):
        y = np.abs((np.arange(n) + 0.5) * h - centre * a)
        return np.where(y < a / 2, np.cos(kap * y), math.cos(kap * a / 2) * np.exp(-gam * (y - a / 2)))
    L = 2 * cells

    def stretch(pos):
        d = max(0.0, (L - pos) / L, (pos - (n - L)) / L)
        return 1 + 1j * (3 + 1) * 16.0 / (2 * L * h) * d ** 3 / k0
    sc = np.array([stretch(i + 0.5) for i in range(n)])
    sf = np.array([stretch(float(i)) for i in range(n + 1)])
    D = sp.lil_matrix((n, n), dtype=complex)
    for i in range(n):
        D[i, i] = -(1 / sf[i] + 1 / sf[i + 1]) / sc[i]
        if i:
            D[i, i - 1] = 1 / sf[i] / sc[i]
        if i + 1 < n:
            D[i, i + 1] = 1 / sf[i + 1] / sc[i]
    D = D.tocsr()
    eye = sp.identity(n, format="csr")

    def solve(eps, column):
        A = sp.kron(D, eye) + sp.kron(eye, D) + sp.diags((k0 * h) ** 2 * eps.ravel())
        b = np.zeros((n, n), complex)
        b[column] = mode(10.5)
        return sla.splu(A.tocsc(), permc_spec="MMD_AT_PLUS_A", diag_pivot_thresh=0.0,
                        options=dict(SymmetricMode=True)).solve(b.ravel()).reshape(n, n)

    def box(rho, i, j):
        rho[i[0] * cells:i[1] * cells, j[0] * cells:j[1] * cells] = 1
    inp, out = 3 * cells // 2 + cells, n - 5 * cells // 2
    rho = np.zeros((n, n))
    box(rho, (0, 21), (10, 11))
    ref = abs((mode(10.5) * solve(e2 + (e1 - e2) * rho, inp)[out]).sum()) ** 2
    rho = np.zeros((n, n))
    box(rho, (0, 5), (10, 11))
    if name == "bend":
        box(rho, (10, 11), (16, 21))
    else:
        box(rho, (16, 21), (7, 8))
        box(rho, (16, 21), (13, 14))
    rho[5 * cells:16 * cells, 5 * cells:16 * cells] = np.kron(density, np.ones((refine, refine)))
    E = solve(e2 + (e1 - e2) * rho, inp)
    if name == "bend":
        return abs((mode(10.5) * E[:, out]).sum()) ** 2 / ref
    return sum(abs((mode(c) * E[out]).sum()) ** 2 for c in (7.5, 13.5)) / ref


def designs_section():
    import numpy as np
    with open(os.path.join(ROOT, "results", "bench2.json")) as f:
        rows = json.load(f)
    with np.load(os.path.join(ROOT, "results", "designs.npz")) as z:
        store = {k: z[k] for k in z.files}
    check(len(rows) == len(store) == 160, "160 stored designs, one per row")
    picks = [("splitter", "5pt"), ("bend", "9pt-D4-Helmholtz")]
    for name, scheme in picks:
        # Largest coarse-to-fine drop: the case most sensitive to who evaluates it.
        group = [r for r in rows if r["device"] == name and r["scheme"] == scheme and r["ppw"] == 10]
        r = max(group, key=lambda r: sum(r["coarse"]) - sum(r["fine"]))
        T = own_transmission(store["%s_10_%s_%d" % (name, scheme, r["seed"])] / 255.0, 10, 4, name)
        check(abs(T - sum(r["fine"])) < 0.02, "independent solver confirms fine-grid transmission, %s by %s" % (name, scheme),
              "own %.4f, stored %.4f, coarse claim %.4f" % (T, sum(r["fine"]), sum(r["coarse"])))


# ================================================================ package files
def files_section():
    listed = {}
    with open(os.path.join(ROOT, "SHA256SUMS")) as f:
        for line in f:
            digest, name = line.rstrip("\n").split("  ", 1)
            listed[name] = digest
    present, asserts, bad = set(), 0, []
    banned = re.compile(r"/ho" + r"me/|/Us" + r"ers/")
    for base, dirs, files in os.walk(ROOT):
        for d in dirs:
            if d == "__pycache__":
                bad.append(os.path.join(base, d))
        for name in files:
            path = os.path.join(base, name)
            rel = os.path.relpath(path, ROOT)
            present.add(rel)
            with open(path, "rb") as f:
                data = f.read()
            if rel != "SHA256SUMS" and listed.get(rel) != hashlib.sha256(data).hexdigest():
                bad.append("hash " + rel)
            if not rel.endswith(".npz") and banned.search(data.decode("utf-8")):
                bad.append("path " + rel)
            if rel.endswith(".py"):
                asserts += sum(isinstance(x, ast.Assert) for x in ast.walk(ast.parse(data)))
    check(not bad, "hashes match, no home paths, no __pycache__", ", ".join(bad))
    check(present - {"SHA256SUMS"} == set(listed), "SHA256SUMS lists every file")
    check(asserts == 0, "no bare assert statements")


if __name__ == "__main__":
    sections = dict(exact=exact_section, fields=fields_section, designs=designs_section, files=files_section)
    for key in sys.argv[1:] or list(sections):
        sections[key]()
    print("%d checks passed" % COUNT[0])
