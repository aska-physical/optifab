"""Exact finite-period stability of a supported cubic truss.

The input is (a_x, a_y, a_z, t_x, t_y, t_z) in the material frame.
A release covers the 4 × 4 × 4 torus, including its parity subgrid.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from .q import Inertia, QError, ldlt_exact, of_ldlt_diag

B, C, B0 = Q(1, 8), Q(1, 2), Q(1, 8)
AXES = range(3)


class Member(NamedTuple):
    """One bar incident on a free joint. Its force vector is density × offset."""

    offset: tuple
    stiffness: Q
    density: Q
    pinned: bool

    @property
    def rest_ratio(self):
        return 1 - self.density / self.stiffness


def _validate(theta):
    if len(theta) != 6 or any(type(x) is not Q for x in theta) or min(theta[:3]) <= 0:
        raise ValueError("expected six Fractions with positive axial stiffnesses")


def members(theta) -> tuple[Member, ...]:
    """Expand a design into its opposite pairs, including both ends of periodic links."""
    _validate(theta)
    bars = []
    for sign in (-1, 1):
        for i in AXES:
            axial = tuple(Q(sign if j == i else 0, 4) for j in AXES)
            face = tuple(Q(sign if j != i else 0) for j in AXES)
            bars.append(Member(axial, theta[i] / 2, theta[3+i] / 2, True))
            bars.append(Member(face, B, -C * theta[3+i], False))
        bars.append(Member((Q(sign),) * 3, B0, Q(0), False))
    return tuple(bars)


def sectors(n: int) -> tuple:
    """Return indices of wavevectors in units of 2π/n."""
    if type(n) is not int or n not in (1, 2, 4):
        raise ValueError("expected one, two or four phases per axis")
    return tuple(product(range(n), repeat=3))


def _weights(k, n):
    # |exp(i k.d) - 1|² at integer quarter turns. The last link is (1,1,1).
    return tuple((0, 2, 4, 2)[(sum(k) - j) * (4 // n) % 4] for j in (*k, 0))


def blocks(theta, n: int) -> tuple:
    """Exact symmetric 3 × 3 sector matrices, with repeated sectors retained."""
    _validate(theta)
    a, t = theta[:3], theta[3:]
    gamma = tuple(a[i] + sum(t) - t[i] for i in AXES)

    @lru_cache(maxsize=64)
    def block(w):
        # Each face link adds -w c t I + w (b + c t) d dᵀ / 2.
        transverse = sum(w[i] * C * t[i] for i in AXES)
        axial = tuple(w[i] * (B + C * t[i]) / 2 for i in AXES)
        body = w[3] * B0 / 3
        diagonal = tuple(gamma[i] - transverse + sum(axial) - axial[i] + body for i in AXES)
        x, y, z = (v + body for v in axial)
        return ((diagonal[0], z, y), (z, diagonal[1], x), (y, x, diagonal[2]))

    return tuple(block(_weights(k, n)) for k in sectors(n))


def _inertia(matrix) -> Inertia:
    try:
        return of_ldlt_diag(ldlt_exact(matrix)[1])
    except QError as error:
        if error.code != "ZERO_PIVOT":
            raise
    # A zero leading minor need not mean singularity. Pivot by congruence
    # on any nonzero diagonal and recurse on its Schur complement.
    for i, row in enumerate(matrix):
        d = row[i]
        if d:
            keep = [j for j in range(len(matrix)) if j != i]
            schur = tuple(tuple(matrix[j][k] - row[j] * row[k] / d for k in keep)
                          for j in keep)
            rest = _inertia(schur)
            return Inertia(rest.pos + (d > 0), rest.neg + (d < 0), rest.zero)
    # Here all diagonals vanish. In dimension ≤ 3 a nonzero off-diagonal
    # gives a (+,−) pivot, leaving at most one scalar.
    if not any(any(row) for row in matrix):
        return Inertia(0, 0, len(matrix))
    last = -matrix[0][1] * matrix[0][2] * matrix[1][2] if len(matrix) == 3 else 0
    return Inertia(1 + (last > 0), 1 + (last < 0), int(len(matrix) == 3 and not last))


def inertia(theta, n: int) -> Inertia:
    """Count signs over the complete periodic displacement space."""
    sign = lru_cache(maxsize=64)(_inertia)
    counts = [sign(m) for m in blocks(theta, n)]
    return Inertia(sum(s.pos for s in counts), sum(s.neg for s in counts),
                   sum(s.zero for s in counts))


def release(theta) -> bool:
    """Require positive rest lengths and strict positive definiteness."""
    return all(bar.rest_ratio > 0 for bar in members(theta)) and inertia(theta, 4).is_pos_def
