"""An off-focus source couples both bounces. Count by elimination, isolate in 4D."""

from dataclasses import dataclass
from fractions import Fraction as Q

from exact import I, determinant, krawczyk, rational
from optics import H, RADIUS, T0, physical, read_row

S = Q(999, 1000)
T = T0 - Q(1, 10000)
CUTS = (-Q(2, 5), Q(0), Q(1, 5), Q(2, 5))


def equations(x, y, u, v):
    """Clear the denominators D and D² from the two collinearity tests."""
    w = (x*x + y*y)*Q(1, 4)
    d = 1 + u*u + v*v
    z = 2 - d
    g = w*w + (3-S)*w + S
    a = (1-S)*(z + d*(3-w))
    # With E = P - sphere centre and normal n/D, the second reflection
    # direction is (2 E.n - D)n/D² - E, where n = (2u,2v,z).
    k = 2*(2*u*x + 2*v*y + z*(w-3)) - d
    return (
        (2*u-d*x)*g - a*x,
        (2*v-d*y)*g - a*y,
        (T*z-2*H*u)*k - d*((T*d-2*u)*(w-3) - (H*d-z)*x),
        -2*H*v*k + d*(2*v*(w-3) + (H*d-z)*y),
    )


@dataclass(frozen=True)
class Dual:
    """One directional derivative over either Q or rational intervals."""
    value: Q | I
    slope: Q | I

    def __add__(self, other):
        if isinstance(other, Dual):
            return Dual(self.value + other.value, self.slope + other.slope)
        return Dual(self.value + other, self.slope)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.value, -self.slope)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, Dual):
            return Dual(self.value*other.value,
                        self.slope*other.value + self.value*other.slope)
        return Dual(self.value*other, self.slope*other)

    __rmul__ = __mul__


def system(point):
    columns = []
    for j in range(4):
        values = equations(*(Dual(x, Q(int(i == j))) for i, x in enumerate(point)))
        columns.append([v.slope for v in values])
    return [v.value for v in values], list(zip(*columns))


def interpolate(values):
    """Coefficients in ascending powers, from samples at 0, 1, ..., n."""
    differences = []
    while values:
        differences.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    # Nested Newton formula in the bases binom(x, i).
    coeff = []
    for i in reversed(range(len(differences))):
        coeff = [(b-i*a)/(i+1) for a, b in zip(coeff + [Q(0)], [Q(0)] + coeff)]
        coeff[0] += differences[i]
    return coeff


def resultant(u):
    """Determinant of the 7-by-7 Sylvester matrix in x at y = v = 0."""
    samples = [equations(Q(x), Q(0), u, Q(0)) for x in range(6)]
    matrix = []
    for index, degree in ((0, 5), (2, 2)):
        poly = interpolate([f[index] for f in samples[:degree+1]])
        for k in range(7-degree):
            matrix.append([Q(0)]*k + poly + [Q(0)]*(6-degree-k))
    return determinant(matrix)


def variations(left, right):
    # Bidegrees (x,u) are (5,2) and (2,4). Two quintic rows and five
    # quadratic rows bound the degree of the determinant in u by 24.
    # Map positive r to the open interval, then clear (1+r)^24.
    left, right = rational(left), rational(right)
    values = [resultant((left+r*right)/(1+r))*(1+r)**24 for r in range(25)]
    coeff = interpolate(values)
    if not coeff[0] or not coeff[-1]:
        raise ValueError("possible path at a partition boundary")
    signs = [x > 0 for x in coeff if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def check(output, boxes=False):
    # Axial source and off-axis target fix the meridional plane. Two
    # different common x at one u would give two independent kernel vectors
    # (1,x,...,x^6), hence all cofactors vanish and the determinant has a
    # multiple root. Descartes counts multiplicities and precludes this.
    bounds = [variations(a, b) for a, b in zip(CUTS, CUTS[1:])]
    if bounds != [1, 1, 1]:
        raise ValueError("inconclusive resultant count")
    lines = output.splitlines()
    centers = {}
    for line, (name, i) in zip(lines, (("chief", 1), ("twin", 2), ("ghost", 0)), strict=True):
        center = read_row(line, name)
        box = krawczyk(system, center, RADIUS)
        u = box[2]
        if not CUTS[i] < u.lo < u.hi < CUTS[i+1] or not physical(box, T, H, S):
            raise ValueError(f"unconfirmed defocused branch {name}")
        centers[name] = list(map(str, center))
    report = {"paths": len(lines), "variation_bounds": bounds}
    if boxes:
        report.update(radius=str(RADIUS), centers=centers)
    return report
