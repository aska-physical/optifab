"""Closed rational intervals and a strict Krawczyk inclusion test."""

from dataclasses import dataclass
from fractions import Fraction as Q


def rational(x):
    if type(x) not in (int, Q):
        raise TypeError("expected an integer or Fraction")
    return Q(x) if type(x) is int else x


@dataclass(frozen=True, slots=True, init=False)
class I:
    lo: Q
    hi: Q

    def __init__(self, lo, hi=None):
        lo = rational(lo)
        hi = lo if hi is None else rational(hi)
        if lo > hi:
            raise ValueError("reversed interval")
        object.__setattr__(self, "lo", lo)
        object.__setattr__(self, "hi", hi)

    def mag(self):
        return max(-self.lo, self.hi)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, y):
        if isinstance(y, I):
            return I(self.lo + y.lo, self.hi + y.hi)
        y = rational(y)
        return I(self.lo + y, self.hi + y)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, I):
            products = (self.lo*y.lo, self.lo*y.hi, self.hi*y.lo, self.hi*y.hi)
            return I(min(products), max(products))
        y = rational(y)
        if y < 0:
            return I(self.hi*y, self.lo*y)
        return I(self.lo*y, self.hi*y)

    __rmul__ = __mul__

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ValueError("interval contains a pole")
        return I(1 / self.hi, 1 / self.lo)

    def __truediv__(self, y):
        return self * (y.reciprocal() if isinstance(y, I) else Q(1) / rational(y))

    def __rtruediv__(self, y):
        return self.reciprocal() * y


def determinant(matrix):
    if not matrix or any(len(row) != len(matrix) for row in matrix):
        raise ValueError("expected a nonempty square matrix")
    a = [list(map(rational, row)) for row in matrix]
    result = Q(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return Q(0)
        if j != pivot:
            a[j], a[pivot] = a[pivot], a[j]
            result = -result
        result *= a[j][j]
        for i in range(j+1, len(a)):
            ratio = a[i][j] / a[j][j]
            a[i] = [x-ratio*y for x, y in zip(a[i], a[j])]
    return result


class SingularMatrix(ValueError):
    """A linear system has no unique solution."""


def inverse(matrix):
    """Gauss-Jordan inverse over Q. A zero pivot column refuses certification."""
    n = len(matrix)
    if not n or any(len(row) != n for row in matrix):
        raise ValueError("expected a nonempty square matrix")
    a = [[rational(x) for x in row] + [Q(int(i == j)) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            raise SingularMatrix("singular matrix")
        a[pivot], a[j] = a[j], a[pivot]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x - a[i][j]*y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def krawczyk(func, center, radius):
    """Prove a unique zero on the returned box, or raise ValueError.

    func supplies F and DF on points and an inclusion extension on intervals.
    With C = DF(c)^-1 the map x -> x - C F(x) has row Lipschitz
    bounds L_i. Check |(C F(c))_i| + r L_i < r in every row, which
    implies both strict inclusion and contraction in the infinity norm.
    """
    c = [rational(x) for x in center]
    r = rational(radius)
    if r <= 0:
        raise ValueError("expected a positive radius")
    box = [I(x-r, x+r) for x in c]
    f, jac = func(c)
    _, enclosure = func(box)
    n = len(c)
    if (len(f) != n or len(jac) != n or len(enclosure) != n
            or any(len(row) != n for row in enclosure)):
        raise ValueError("incompatible system dimensions")
    values = [rational(x) for x in f]
    columns = [[x if isinstance(x, I) else rational(x) for x in col]
               for col in zip(*enclosure)]
    for i, row in enumerate(inverse(jac)):
        correction = abs(sum(a*b for a, b in zip(row, values)))
        bound = Q(0)
        for j, col in enumerate(columns):
            entry = I(int(i == j))
            for a, b in zip(row, col):
                if a and b:
                    entry -= a*b
            bound += entry.mag()
        if correction + r*bound >= r:
            raise ValueError("Krawczyk inclusion failed")
    return box
