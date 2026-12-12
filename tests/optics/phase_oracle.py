"""Exact optical testbeds in turns. Independent of the C solver and NumPy."""

from fractions import Fraction as Q
from random import Random

HALF = Q(1, 2)


def principal(x):
    # Select (-1/2, 1/2], including the tie at positive half a turn.
    return x + (HALF - x) // 1


def fixture(pattern):
    """A sampled quartic pupil with integer, rational and missing readings."""
    n = 25
    rng = Random(812)
    if pattern == "clean":
        bad = set()
    elif pattern == "sparse":
        bad = set(rng.sample(range(n*n), n*n//4))
    elif pattern == "dust":
        bad = {n*i+j for i in range(6, 18) for j in range(6, 19)}
    else:
        raise ValueError("unknown fixture")

    field, measured, counts = [], [], []
    for i in range(n):
        y = i - n//2
        row, observed, z = [], [], []
        for j in range(n):
            x = j - n//2
            numerator = (9001 + 10470*x - 6300*y + 242*x*x - 133*y*y + 105*x*y
                         + 4*x*x*y - 3*x*y*y + x**4 + y**4)
            g = Q(numerator, 65536 if pattern == "clean" else 65537)
            # Fixture counts use integer division, independently of principal().
            k = (2*g.numerator + g.denominator - 1) // (2*g.denominator)
            a = g - k
            if n*i+j in bad:
                spike = Q(21503, 65537)
                a = None if (i+j) % 2 else (a - spike if a > 0 else a + spike)
            row.append(g)
            z.append(k)
            observed.append(a)
        field.append(row)
        counts.append(z)
        measured.append(observed)
    return field, measured, counts


def extend(five, count):
    # Δ^5 vanishes for quartics. Its integer coefficients commute with reduction mod 1.
    line = list(five)
    for _ in range(count):
        a, b, c, d, e = line[-5:]
        line.append(principal(a - 5*b + 10*c - 10*d + 5*e))
    return line[5:]


def correct_line(values):
    # In the corrupted fixtures the readings are residues over F_65537.
    # Two different quartics can coincide at most four times. More than
    # (n+4)/2 matches uniquely selects a word. A pure erasure pass can
    # instead interpolate five known values if all other known ones agree.
    n = len(values)
    for start in range(n-4):
        window = list(values[start:start+5])
        if None in window:
            continue
        fit = (extend(window[::-1], start)[::-1] + window +
               extend(window, n-start-5))
        matches = sum(a == b for a, b in zip(values, fit))
        if 2*matches > n + 4 or matches == n - values.count(None):
            return fit
    return [None]*n


def recover(y):
    """Repair wrapped rows, then whole missing rows by column interpolation.

    The testbeds have runs of five good samples. This decoder can abstain on
    other layouts. A separate exact comparison checks the *entire* recovered
    field, including every inferred count, against the generating polynomial.
    """
    if len(y) < 5 or len(y[0]) < 5 or any(len(row) != len(y[0]) for row in y):
        raise ValueError("need a rectangular pupil at least five samples wide and high")
    if any(a is not None and (type(a) not in (int, Q) or not -HALF < a <= HALF)
           for row in y for a in row):
        raise ValueError("need rational, principal turns")
    rows = [correct_line(row) for row in y]
    repaired = list(zip(*(correct_line(col) for col in zip(*rows))))
    if any(None in row for row in repaired):
        raise ValueError("insufficient clean interpolation windows")
    g = []
    for row in repaired:
        prev = g[-1][0] if g else row[0]
        line = []
        for a in row:
            prev += principal(a-prev)
            line.append(prev)
        if g and any(abs(a-b) >= HALF for a, b in zip(g[-1], line)):
            raise ValueError("inconsistent vertical lift")
        g.append(line)
    centre = g[len(g)//2][len(g[0])//2]
    shift = centre - principal(centre)
    g = [[a-shift for a in row] for row in g]
    turns = [[a-b for a, b in zip(row, w)] for row, w in zip(g, repaired)]
    if any(k.denominator != 1 for row in turns for k in row):
        raise ValueError("fractional wrap count")
    bad = [[a != b for a, b in zip(row, w)] for row, w in zip(y, repaired)]
    return g, [[int(k) for k in row] for row in turns], bad


def check(field, measured, counts, bad):
    """Check an integer lift and support, even on unobserved pixels."""
    n = len(field)
    if not n or any(len(a) != n or any(len(row) != n for row in a)
                    for a in (field, measured, counts, bad)):
        raise ValueError("mismatched square fixtures")
    if not -HALF < field[n//2][n//2] <= HALF:
        raise ValueError("ambiguous piston")
    for i, row in enumerate(field):
        for j, value in enumerate(row):
            k, y = counts[i][j], measured[i][j]
            if type(value) not in (int, Q) or type(k) is not int:
                raise ValueError("need exact field and integer counts")
            if y is not None and (type(y) not in (int, Q) or not -HALF < y <= HALF):
                raise ValueError("need exact principal readings")
            if not -HALF < value-k <= HALF:
                raise ValueError("wrong integer lift")
            if bad[i][j] is not (y != value-k):
                raise ValueError("wrong support")
            if ((i and abs(value-field[i-1][j]) >= HALF) or
                    (j and abs(value-row[j-1]) >= HALF)):
                raise ValueError("undersampled fixture")
