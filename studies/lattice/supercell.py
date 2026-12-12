"""Independent real-space checks for the supported truss, with periodic wrap."""

from fractions import Fraction
from math import gcd, lcm

import numpy as np

from optifab.lattice import B, B0, C
from optifab.q import Inertia


def _stamp(theta, n, *, exact):
    if type(n) is not int or n not in (1, 2, 4):
        raise ValueError("expected one, two or four cells per side")
    if exact:
        if len(theta) != 6 or any(type(x) is not Fraction for x in theta):
            raise ValueError("expected six Fractions")
        b, b0, c = B, B0, C
        dtype = object
    else:
        theta = np.asarray(theta)
        if theta.shape != (6,) or theta.dtype.kind not in "iuf" or not np.isfinite(theta).all():
            raise ValueError("expected six finite real parameters")
        theta = theta.astype(float, copy=False)
        b, b0, c = map(float, (B, B0, C))
        dtype = float
    if min(theta[:3]) <= 0:
        raise ValueError("anchor stiffness must be positive")

    # Each pinned pair acts only on the central node. Each bar between
    # free nodes contributes H on each endpoint and -H on each cross term.
    eye = np.eye(3, dtype=int).astype(dtype)
    anchor = np.diag(theta[:3])
    for e, t in zip(eye, theta[3:]):
        anchor += t * (eye - np.outer(e, e))

    count = n**3
    matrix = np.full((count, count, 3, 3), Fraction(0) if exact else 0, dtype=dtype)
    nodes = np.arange(count)
    matrix[nodes, nodes] = anchor
    if n > 1:
        grid = nodes.reshape(n, n, n)
        directions = [(0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1)]
        for i, shift in enumerate(directions):
            dest = np.roll(grid, tuple(-s for s in shift), axis=(0, 1, 2)).ravel()
            axial, transverse = (b, -c * theta[3 + i]) if i < 3 else (b0, 0)
            projection = np.outer(shift, shift).astype(dtype)
            h = transverse * eye + ((axial - transverse) / sum(shift)) * projection
            # Each translated index list is a permutation. Keep both
            # contributions even when forward and backward neighbors coincide.
            matrix[nodes, nodes] += h
            matrix[dest, dest] += h
            matrix[nodes, dest] -= h
            matrix[dest, nodes] -= h
    return matrix.transpose(0, 2, 1, 3).reshape(3 * count, 3 * count)


def assemble(theta, n):
    """Return the binary64 supercell tangent in lexicographic site order."""
    return _stamp(theta, n, exact=False)


def exact_matrix(theta, n):
    """Return the full rational tangent, without using any Bloch sectors."""
    return _stamp(theta, n, exact=True)


def _eliminate(row, pivot, col):
    """Eliminate one entry, always rescaling the row by a positive factor."""
    if row[col] == 0:
        return row
    p, q = pivot[col], row[col]
    common = gcd(p, q) if p > 0 else -gcd(p, q)
    p, q = p // common, q // common
    updated = [p * x - q * y for x, y in zip(row, pivot)]
    divisor = gcd(*updated)
    if divisor > 1:
        return [x // divisor for x in updated]
    return updated


def _inertia(matrix):
    """Fraction-free block LDLᵀ on the full matrix, with positive row scales.

    The active rows represent D S where D is positive diagonal and S is
    the symmetric Schur complement. Elimination cancels the pivot row's
    scale. Removing common factors keeps integer sizes manageable.
    """
    rows = []
    for row in matrix:
        scale = lcm(*(x.denominator for x in row))
        rows.append([x.numerator * (scale // x.denominator) for x in row])
    pos = neg = zero = 0
    while rows:
        pivot = rows.pop()
        if pivot[-1]:
            pos += int(pivot[-1] > 0)
            neg += int(pivot[-1] < 0)
            rows = [_eliminate(r, pivot, -1)[:-1] for r in rows]
        elif any(pivot):
            # With zero diagonal and nonzero coupling the symmetric 2x2
            # pivot has negative determinant. Eliminate its two columns.
            j = next(i for i, x in enumerate(pivot) if x)
            other = rows.pop(j)
            for i, r in enumerate(rows):
                r = _eliminate(_eliminate(r, other, -1), pivot, j)
                rows[i] = r[:j] + r[j + 1:-1]
            pos += 1
            neg += 1
        else:
            zero += 1
            for r in rows:
                r.pop()
    return Inertia(pos, neg, zero)


def exact_inertia(theta, n):
    """Compute Sylvester inertia directly on the explicit real-space truss."""
    matrix = exact_matrix(theta, n)
    if n < 4:
        return _inertia(matrix)
    # Reduce fill using one real congruence. First check that translating
    # both endpoints by half the width really does exchange identical halves.
    m = len(matrix) // 2
    a, b = matrix[:m, :m], matrix[:m, m:]
    if not np.array_equal(a, matrix[m:, m:]) or not np.array_equal(b, matrix[m:, :m]):
        raise ValueError("broken supercell translation")
    plus, minus = _inertia(a + b), _inertia(a - b)
    return Inertia(plus.pos + minus.pos, plus.neg + minus.neg, plus.zero + minus.zero)
