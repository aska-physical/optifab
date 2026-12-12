"""Rational rotation witnesses independent of the numerical alignment solver."""

from fractions import Fraction as Q
from itertools import combinations

E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
RAYS = E + ((Q(3, 5), Q(4, 5), 0), (Q(-4, 5), 0, Q(3, 5)))


def transpose(a):
    return tuple(zip(*a))


def product(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in transpose(b))
                 for row in a)


def add(a, b, sign=1):
    return tuple(tuple(x + sign * y for x, y in zip(row, col)) for row, col in zip(a, b))


def det(a):
    (u, v, w), (x, y, z), (p, q, r) = a
    return u * (y*r - z*q) - v * (x*r - z*p) + w * (x*q - y*p)


def inverse(a):
    # Cramer's rule on the three basis vectors.
    cols = transpose(a)
    return tuple(tuple(Q(det(cols[:i] + (e,) + cols[i+1:]), det(a)) for e in E)
                 for i in range(3))


def cayley(x, y, z):
    skew = ((0, -z, y), (z, 0, -x), (-y, x, 0))
    return product(add(E, skew, -1), inverse(add(E, skew)))


def multiply(p, q):
    a, b, c, d = p
    u, v, w, t = q
    return (a*u - b*v - c*w - d*t, a*v + b*u + c*t - d*w,
            a*w - b*t + c*u + d*v, a*t + b*w - c*v + d*u)


def check_sdp(q, observed, bound=0):
    """Prove the squared chord loss has exact primal and dual value zero."""
    if (len(q) != 4 or len(observed) != len(RAYS) or not any(q)
            or any(type(x) not in (int, Q) for row in (*observed, q) for x in row)):
        raise ValueError("invalid rational pose")
    # For unit q each loss is ||(0,y)q - q(0,x)||² by quaternion isometry.
    # Stack these linear maps as A. Certify PSD of AᵀA - bound I by a sum
    # of squares. This certificate only handles non-positive lower bounds.
    if type(bound) not in (int, Q) or bound > 0:
        raise ValueError("invalid dual witness")
    basis = ((1, 0, 0, 0),) + tuple((0, *e) for e in E)
    rows = []
    for x, y in zip(RAYS, observed):
        lhs = tuple(multiply((0, *y), e) for e in basis)
        rhs = tuple(multiply(e, (0, *x)) for e in basis)
        rows.extend(transpose(add(lhs, rhs, -1)))
    # The rank-one witness P is rational even when ||q|| is irrational.
    norm2 = sum(x*x for x in q)
    p = tuple(tuple(Q(x*y, norm2) for y in q) for x in q)
    # tr(A P Aᵀ) minus the certified lower bound.
    objective = sum(x*y for u, v in zip(rows, product(rows, p)) for x, y in zip(u, v))
    if sum(p[i][i] for i in range(4)) != 1 or objective != bound:
        raise ValueError("non-zero SDP gap")


def check(r):
    if len(r) != 3 or any(len(row) != 3 or any(type(x) not in (int, Q) for x in row) for row in r):
        raise ValueError("need an exact 3 by 3 matrix")
    if product(r, transpose(r)) != E or det(r) != 1:
        raise ValueError("invalid oriented frame")

    # All principal triple minors, including the coplanar cases.
    observed = product(RAYS, transpose(r))
    gram = product(observed, transpose(observed))
    if gram != product(RAYS, transpose(RAYS)):
        raise ValueError("Gram mismatch")
    for indices in combinations(range(len(RAYS)), 3):
        minor = tuple(tuple(gram[i][j] for j in indices) for i in indices)
        if det(minor) < 0 or det(minor) != det(tuple(observed[i] for i in indices))**2:
            raise ValueError("invalid Gram determinant")

    diagonal = [r[i][i] for i in range(3)]
    chart = 0 if sum(diagonal) > Q(-1, 2) else 1 + diagonal.index(max(diagonal))
    shift = tuple(tuple(x if not chart or i == chart - 1 else -x for x in row)
                  for i, row in enumerate(E))
    a = product(shift, r)
    s = product(add(E, a, -1), inverse(add(E, a)))
    if add(s, transpose(s)) != ((0, 0, 0),) * 3:
        raise ValueError("inverse Cayley map is not skew")
    xyz = s[2][1], s[0][2], s[1][0]
    if product(shift, cayley(*xyz)) != r:
        raise ValueError("hinge round trip failed")
    local = (1, *(-t for t in xyz))
    check_sdp(multiply((0, *E[chart - 1]), local) if chart else local, observed)
    kappa_squared = 1 + sum(t*t for t in xyz)
    if kappa_squared >= 8:
        raise ValueError("unsafe conditioning")
    return chart, kappa_squared


def cases():
    for q in ((0, 0, 0), (2, 0, 0), (Q(1, 2), Q(-2, 3), Q(7, 9)),
              (3, 4, 5), (10**20, 1, 1), (1, 10**20, 1), (-2, -3, -2)):
        yield cayley(*q)
    for axis in (*E, (1, 1, 1), (3, 4, 5)):
        # Projector onto the invariant axis minus projector onto its complement.
        norm2 = sum(x*x for x in axis)
        yield tuple(tuple(Q(2*x*y, norm2) - e for y, e in zip(axis, row))
                    for x, row in zip(axis, E))


def blend_witness(t):
    """Interpolate from I to the positive half-turn about x, 0 <= t <= 1."""
    if type(t) not in (int, Q) or not 0 <= t <= 1:
        raise ValueError("need a rational fraction in the unit interval")
    # Double-angle formula for the normalised weighted half-angle pair.
    b = t*t*(3 - 2*t)
    a = 1 - b
    c = Q(a*a - b*b, a*a + b*b)
    s = Q(2*a*b, a*a + b*b)
    r = ((1, 0, 0), (0, c, -s), (0, s, c))
    check(r)
    return r
