"""Replay every six-bar candidate with exact rational enclosures on SE(3)."""

from itertools import combinations
from pathlib import Path

from exact import Q, determinant, inverse, krawczyk


BASIS = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
FLEX = (-13, -16, -16, 0, 36, -36)
RADIUS = Q(1, 10**13)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return [a[j]*b[k] - a[k]*b[j] for j, k in ((1, 2), (2, 0), (0, 1))]


def perturb(legs):
    return [(a, b, length2 + Q(error, 10**6))
            for (a, b, length2), error in zip(legs, (1, -2, 3, -4, 5, -6), strict=True)]


def tripod(beta, height, noise=False):
    """Each platform joint connects to the two opposite base joints."""
    base = [[3*x-1 for x in e] for e in BASIS]
    legs = []
    for j in range(3):
        b = [beta[j]*x for x in base[j]]
        for i, a in enumerate(base):
            if i == j:
                continue
            d = [y + height - x for x, y in zip(a, b)]
            legs.append((a, b, dot(d, d)))
    if noise:
        legs = perturb(legs)
    check_circles(legs)
    return legs


def check_circles(legs):
    """Geometric hypotheses of the sixteen-solution bound."""
    platform = []
    for (a, b, l2), (other, joint, m2) in zip(legs[::2], legs[1::2]):
        delta = [x-y for x, y in zip(a, other)]
        d2 = dot(delta, delta)
        if b != joint or 4*l2*d2 <= (l2-m2+d2)**2:
            raise ValueError("expected two spheres meeting in a circle")
        platform.append(b)
    p, q, r = platform
    if not any(cross([x-y for x, y in zip(q, p)], [x-y for x, y in zip(r, p)])):
        raise ValueError("collinear platform")


def fixtures():
    rows = [list(map(Q, s.split())) for s in
            Path(__file__).with_name("dietmaier.txt").read_text("ascii").splitlines()]
    if len(rows) != 6 or any(len(row) != 7 or row[-1] <= 0 for row in rows):
        raise ValueError("invalid hexapod data")
    original = [(r[:3], r[3:6], r[6]) for r in rows]
    yield "dietmaier", original, 40, None
    yield "dietmaier_noisy", perturb(original), 40, None
    for noise in (False, True):
        h = Q(9, 5)
        yield "noisy" if noise else "balanced", tripod([Q(-7, 10)]*3, h, noise), 16, h
    yield "near", tripod([Q(799, 1000), Q(-2, 5), Q(-2, 5)], Q(3)), 16, Q(3)


def frame(chart, u):
    """Rotation and spatial angular velocities per unit chart displacement."""
    if type(chart) is not int or chart not in (0, 1) or len(u) != 3:
        raise ValueError("invalid chart")
    sign = 1 - 2*chart
    r = dot(u, u)
    k = Q(2) / (1+r)
    s = sign * (1-r) * k / 2
    v = [k*t for t in u]
    x, y, z = v
    rotation = [
        [1-2*(y*y+z*z), 2*(x*y-s*z), 2*(x*z+s*y)],
        [2*(x*y+s*z), 1-2*(x*x+z*z), 2*(y*z-s*x)],
        [2*(x*z-s*y), 2*(y*z+s*x), 1-2*(x*x+y*y)],
    ]
    # 2 Im((partial_i q) conjugate(q)) for q=(s,v).
    axes = [[2*k*(s*b + sign*t*w + c) for b, w, c in zip(e, v, cross(v, e))]
            for t, e in zip(u, BASIS)]
    return rotation, axes


def geometry(legs, chart, state):
    rotation, axes = frame(chart, state[:3])
    values, rows = [], []
    for a, b, length2 in legs:
        r = [dot(row, b) for row in rotation]
        d = [x+y-z for x, y, z in zip(r, state[3:], a)]
        values.append(dot(d, d) - length2)
        rows.append(cross(r, d) + d)
    return values, rows, axes, rotation


def system(legs, chart, state):
    f, rows, axes, _ = geometry(legs, chart, state)
    derivatives = [[2*dot(axis, row[:3]) for axis in axes] + [2*t for t in row[3:]]
                   for row in rows]
    return f, derivatives


def stiffness(legs, midpoint, enclosure):
    """Lower bounds on det(K) and lambda_min(K) for unit axial springs.

    W is the twist Jacobian of half squared lengths. J = diag(1/L) W.
    Bound ||I-CW||_2 by sqrt(6) times its maximum absolute row sum.
    """
    c = inverse(midpoint)
    columns = list(zip(*enclosure))
    rho = 3*max(sum((dot(row, col) - int(i == j)).mag()
                    for j, col in enumerate(columns)) for i, row in enumerate(c))
    if rho >= 1:
        raise ValueError("stiffness not certified")
    lengths2 = [leg[2] for leg in legs]
    det_bound = determinant(midpoint)**2 * (1-rho)**12
    for length2 in lengths2:
        det_bound /= length2
    # J^-1 = (CW)^-1 C diag(L). Bound the second factor by Frobenius.
    norm2 = sum(x*x*length2 for row in c for x, length2 in zip(row, lengths2))
    return det_bound, (1-rho)**2 / norm2


def singular_control():
    legs = tripod([Q(4, 5), Q(-2, 5), Q(-2, 5)], Q(3))
    values, rows, _, _ = geometry(legs, 0, [Q(0)]*3 + [Q(3)]*3)
    if any(values) or any(dot(row, FLEX) for row in rows) or determinant(rows):
        raise ValueError("missing infinitesimal flex")
    for indices in combinations(range(6), 5):
        if determinant([r[:5] for i, r in enumerate(rows) if i in indices]):
            return 5
    raise ValueError("expected rank five")


def certify(legs, chart, initial, witnesses=None):
    if len(initial) != 6 or any(type(x) is not Q for x in initial):
        raise ValueError("expected six rational coordinates")

    def equations(x):
        return system(legs, chart, x)

    # One independent Newton correction rounded on a rational grid.
    values, derivative = equations(initial)
    center = [Q(round((x-dot(row, values))*10**18), 10**18)
              for x, row in zip(initial, inverse(derivative))]
    box = krawczyk(equations, center, RADIUS)
    _, midpoint, _, _ = geometry(legs, chart, center)
    _, enclosure, _, rotation = geometry(legs, chart, box)
    bounds = stiffness(legs, midpoint, enclosure)
    if witnesses is not None:
        witnesses.append({"chart": chart, "center": list(map(str, center)),
                          "det_K_ge": lower(bounds[0]), "lambda_min_ge": lower(bounds[1])})
    return [x for row in rotation for x in row] + box[3:], bounds


def separation(a, b):
    """Lower bound on max-entry distance in (R,p), invariant to the lift."""
    return max(max(x.lo-y.hi, y.lo-x.hi) for x, y in zip(a, b))


def nominal(pose, height):
    if height is None:
        if pose[-1].lo <= Q(1, 2) <= pose[-1].hi:
            raise ValueError("ambiguous height")
        return pose[-1].lo > Q(1, 2)
    target = [x for row in BASIS for x in row] + [height]*3
    delta = [x-y for x, y in zip(pose, target)]
    limit = Q(1, 10000)
    if max(x.mag() for x in delta) < limit:
        return True
    if any(x.lo > limit or x.hi < -limit for x in delta):
        return False
    raise ValueError("ambiguous pose")


def flipped_count(poses, selected, height):
    axis = BASIS[2] if height is None else (1, 1, 1)
    normals = [[dot(pose[j:j+3], axis) for j in (0, 3, 6)] for pose in poses]
    signs = [dot(normals[selected], n) for n in normals]
    if any(x.lo <= 0 <= x.hi for x in signs):
        raise ValueError("ambiguous mirror orientation")
    return sum(1 for x in signs if x.hi < 0)


def lower(x):
    """Compact strictly positive dyadic lower bound."""
    if x <= 0:
        raise ValueError("expected a strictly positive margin")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    value = Q(2)**k
    return str(value if value <= x else value/2)


def encode(legs):
    def decimal(x):
        scaled = x*10**12
        if scaled.denominator != 1:
            raise ValueError("fixture exceeds decimal precision")
        return str(scaled.numerator) + "e-12"

    return "".join(" ".join(map(decimal, [*a, *b, length2])) + "\n"
                   for a, b, length2 in legs)


def check(legs, expected, height, output, boxes=False):
    witnesses = [] if boxes else None
    poses, margins = [], []
    if len(output.splitlines()) != expected:
        raise ValueError("incomplete or duplicated assembly count")
    for line in output.splitlines():
        chart, *coords = line.split()
        pose, bounds = certify(legs, int(chart), list(map(Q, coords)), witnesses)
        poses.append(pose)
        margins.append(bounds)
    gap = min(separation(x, y) for x, y in combinations(poses, 2))
    selected = [i for i, pose in enumerate(poses) if nominal(pose, height)]
    if len(selected) != 1:
        raise ValueError("expected one nominal assembly")
    if height is not None:
        # For noiseless fixtures the nominal box must contain the planted pose.
        values, _ = system(legs, 0, [Q(0)]*3 + [height]*3)
        target = [x for row in BASIS for x in row] + [height]*3
        if not any(values) and not all(x.lo <= y <= x.hi
                                       for x, y in zip(poses[selected[0]], target)):
            raise ValueError("missing planted pose")
    result = {
        "assemblies": len(poses),
        "ghosts": len(poses)-1,
        "flipped": flipped_count(poses, selected[0], height),
        "separation_ge": lower(gap),
        "det_K_ge": lower(min(m[0] for m in margins)),
        "lambda_min_ge": lower(min(m[1] for m in margins)),
        "nominal_lambda_min_ge": lower(margins[selected[0]][1]),
    }
    if boxes:
        result.update(radius=str(RADIUS), boxes=witnesses, nominal_index=selected[0])
    return result


def run(search, boxes=False):
    report = {"singular_rank": singular_control()}
    for name, legs, expected, height in fixtures():
        report[name] = check(legs, expected, height, search(encode(legs)), boxes)
        if name == "near":
            values, rows, _, _ = geometry(legs, 0, [Q(0)]*3 + [height]*3)
            if any(values):
                raise ValueError("invalid Rayleigh test pose")
            rayleigh = sum(dot(row, FLEX)**2/leg[2] for row, leg in zip(rows, legs))
            report[name]["nominal_lambda_min_le"] = str(rayleigh / dot(FLEX, FLEX))
    return report
