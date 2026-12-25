"""Five-point and isotropic 4:1 nine-point Laplacians on a square grid.

Conventions
-----------
Grid spacing h.  Every operator here is the *dimensionless* one, h^2 * Laplacian.
With X = 4 sin^2(kx h / 2) and Y = 4 sin^2(ky h / 2) the symbols are -q, where

    five-point : q = X + Y
    nine-point : q = X + Y - X Y / 6          (range [0, 16/3])

The second line is the factorisation  Delta_9 = dxx + dyy + (1/6) dxx dyy, which
is also how the PML version in ``helmholtz.py`` is built.
"""
from fractions import Fraction
from math import cos, pi, sin, sqrt

import numpy as np

W_AXIAL = Fraction(2, 3)
W_DIAGONAL = Fraction(1, 6)
W_CENTRE = Fraction(-10, 3)

FIVE_POINT = ((Fraction(0), Fraction(1), Fraction(0)),
              (Fraction(1), Fraction(-4), Fraction(1)),
              (Fraction(0), Fraction(1), Fraction(0)))
NINE_POINT = ((W_DIAGONAL, W_AXIAL, W_DIAGONAL),
              (W_AXIAL, W_CENTRE, W_AXIAL),
              (W_DIAGONAL, W_AXIAL, W_DIAGONAL))

# Largest value of q over all lattice wavevectors.
Q_MAX_5 = Fraction(8)
Q_MAX_9 = Fraction(16, 3)

# Exact stability limits.  s = (c dt / h)^2 for wave schemes, tau = D dt / h^2
# for explicit Euler applied to the heat equation (a different problem).
EULER_TAU_MAX_5 = 2 / Q_MAX_5            # 1/4
EULER_TAU_MAX_9 = 2 / Q_MAX_9            # 3/8
LEAPFROG_S_MAX_5 = 4 / Q_MAX_5           # 1/2
LEAPFROG_S_MAX_9 = 4 / Q_MAX_9           # 3/4
LAX_WENDROFF_S_MAX_9 = (13.0 - sqrt(61.0)) / 8.0   # root of 16 s^2 - 52 s + 27

HELMHOLTZ_SCHEMES = ("5pt", "5pt-tuned", "9pt-D4", "9pt-D4-Helmholtz", "9pt-D4-M")
TIME_SCHEMES = ("5pt", "9pt-D4", "9pt-D4-LW")


def is_nine_point(scheme):
    return scheme.startswith("9pt")


def symbol_q(scheme, kxh, kyh):
    """q >= 0 with (h^2 Laplacian_h) e^{i k.x} = -q e^{i k.x}."""
    X = 4.0 * np.sin(np.asarray(kxh) / 2.0) ** 2
    Y = 4.0 * np.sin(np.asarray(kyh) / 2.0) ** 2
    return X + Y - X * Y / 6.0 if is_nine_point(scheme) else X + Y


def laplacian(u, scheme):
    """h^2 * Laplacian of a 2-D array with zero values outside the array."""
    p = np.pad(u, 1)
    ax = p[2:, 1:-1] + p[:-2, 1:-1] + p[1:-1, 2:] + p[1:-1, :-2]
    if not is_nine_point(scheme):
        return ax - 4.0 * u
    dg = p[2:, 2:] + p[2:, :-2] + p[:-2, 2:] + p[:-2, :-2]
    return (4.0 * ax + dg - 20.0 * u) / 6.0


def helmholtz_mass(scheme, k2h2):
    """Local mass term: the number that replaces (k h)^2 in the discrete equation.

    ``9pt-D4-Helmholtz`` cancels the isotropic +|xi|^4/12 term exactly to that
    order; ``5pt-tuned`` can only cancel the angular *mean* (+|xi|^4/16) of the
    five-point error, which is the best any scalar correction can do for it.
    """
    if scheme == "9pt-D4-Helmholtz":
        return k2h2 * (1.0 - k2h2 / 12.0)
    if scheme == "5pt-tuned":
        return k2h2 * (1.0 - k2h2 / 16.0)
    return k2h2


def helmholtz_mass_derivative(scheme, k2h2):
    if scheme == "9pt-D4-Helmholtz":
        return 1.0 - k2h2 / 6.0
    if scheme == "5pt-tuned":
        return 1.0 - k2h2 / 8.0
    return np.ones_like(k2h2)


def _solve_wavenumber(residual, guess):
    """Smallest positive root of an increasing function, bracketed near guess."""
    from scipy.optimize import brentq
    return brentq(residual, 0.5 * guess, 1.6 * guess, xtol=1e-15, rtol=1e-14)


def numerical_wavenumber_helmholtz(scheme, ppw, theta):
    """k_num h of the frequency-domain scheme in a uniform medium."""
    kh = 2.0 * pi / ppw
    c, s = cos(theta), sin(theta)
    if scheme == "9pt-D4-M":
        # (I + Delta_5/12) multiplies the mass term.
        def f(k):
            return (symbol_q(scheme, k * c, k * s)
                    - kh * kh * (1.0 - symbol_q("5pt", k * c, k * s) / 12.0))
    else:
        m = helmholtz_mass(scheme, kh * kh)

        def f(k):
            return symbol_q(scheme, k * c, k * s) - m
    return _solve_wavenumber(f, kh)


def numerical_wavenumber_time(scheme, ppw, theta, courant2):
    """k_num h of the time-stepping scheme at fixed physical frequency."""
    kh = 2.0 * pi / ppw
    c, s = cos(theta), sin(theta)
    rhs = 4.0 * sin(kh * sqrt(courant2) / 2.0) ** 2 / courant2

    def f(k):
        q = symbol_q(scheme, k * c, k * s)
        if scheme == "9pt-D4-LW":
            q = q + (1.0 - courant2) / 12.0 * q * q
        return q - rhs
    return _solve_wavenumber(f, kh)


def phase_velocity_error(scheme, ppw, theta, courant2=None):
    """c_num / c - 1 (signed).  courant2=None selects the frequency domain."""
    kh = 2.0 * pi / ppw
    k = (numerical_wavenumber_helmholtz(scheme, ppw, theta) if courant2 is None
         else numerical_wavenumber_time(scheme, ppw, theta, courant2))
    return kh / k - 1.0


def worst_phase_error_deg(scheme, ppw, wavelengths=20.0, courant2=None, n_theta=46):
    """Largest |phase error| in degrees over 0..45 deg after the given path."""
    kh = 2.0 * pi / ppw
    worst = 0.0
    for theta in np.linspace(0.0, pi / 4.0, n_theta):
        k = (numerical_wavenumber_helmholtz(scheme, ppw, theta) if courant2 is None
             else numerical_wavenumber_time(scheme, ppw, theta, courant2))
        worst = max(worst, abs(k / kh - 1.0))
    return worst * 360.0 * wavelengths


def required_ppw(scheme, tol_deg=1.0, wavelengths=20.0, courant2=None):
    """Points per wavelength at which the worst-angle phase error equals tol_deg."""
    from scipy.optimize import brentq
    return brentq(lambda p: worst_phase_error_deg(scheme, p, wavelengths, courant2) - tol_deg,
                  5.0, 2000.0, xtol=1e-9)


def lax_wendroff_growth_ok(courant2, q):
    """True when both roots of the LW leapfrog recurrence lie on the unit circle."""
    g = courant2 * (q + (1.0 - courant2) / 12.0 * q * q)
    return 0.0 <= g <= 4.0
