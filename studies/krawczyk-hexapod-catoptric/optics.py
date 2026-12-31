"""Exact checks for two reflections off a paraboloid and a spherical cap."""

from fractions import Fraction as Q

from exact import krawczyk

T0, H = Q(125, 2197), Q(1314, 2197)
FOLD = Q(1, 5)
RADIUS = Q(1, 10**10)
TOL = Q(1, 10**8)
BRANCHES = ("chief", "twin", "ghost", "back")
BASELINES = ("newton", "lm")


def decimal(q):
    """Round an input for the numerical search only."""
    n = round(q * 10**24)
    return f"{'-' if n < 0 else ''}{abs(n)//10**24}.{abs(n)%10**24:024d}"


def targets():
    # 104 distinct samples per decade, balancing the eight initial conditions.
    for exponent in range(5, 15):
        for k in range(103, -1, -1):
            yield T0 - Q(104 + 9*k, 104 * 10**exponent), H


def stream(pairs):
    return "".join(f"{decimal(t)} {decimal(h)}\n" for t, h in pairs)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def sub(a, b):
    return [x-y for x, y in zip(a, b, strict=True)]


def geometry(point, t, h, s):
    x, y, u, v = point
    r = u*u + v*v
    n = [2*u/(1+r), 2*v/(1+r), (1-r)/(1+r)]
    p = [x, y, (x*x+y*y)/4]
    q = [n[0], n[1], 3+n[2]]
    return [[0, 0, s], p, q, [t, 0, 3+h]], [[-x/2, -y/2, 1], [-a for a in n]]


def incidence(box, t, h, s):
    points, normals = geometry(box, t, h, s)
    return [dot(normal, sub(points[i+j], points[i]))
            for i, normal in enumerate(normals, 1) for j in (-1, 1)]


def physical(box, t, h, s):
    x, y, u, v = box
    return ((x*x+y*y).hi <= 1 and (u*u+v*v).hi <= Q(4, 25)
            and all(d.lo > 0 for d in incidence(box, t, h, s)))


def focused(point, t, h):
    """F and DF in the stereographic coordinates of the spherical mirror."""
    x, y, u, v = point
    r = u*u + v*v
    d = 1 + r
    a = 4*h - 2 - (4*h + 2)*r
    b = (6-2*r)*t - (4*h + 2)*u
    c = -(4*h + 2)*v
    return ([x*d-2*u, y*d-2*v, t*(-1+6*r-r*r)+u*a, v*a],
            [[d, 0, 2*(x*u-1), 2*x*v],
             [0, d, 2*y*u, 2*(y*v-1)],
             [0, 0, a+2*u*b, 2*v*b],
             [0, 0, 2*u*c, a+2*v*c]])


def certify(t, h, candidates):
    """Four disjoint u intervals exhaust the meridional quartic."""
    boxes = {}
    for name, (lo, hi) in zip(BRANCHES, ((0, FOLD), (FOLD, Q(2, 5)),
                                         (Q(-2, 5), 0), (-100, -1))):
        box = krawczyk(lambda x: focused(x, t, h), candidates[name], RADIUS)
        u = box[2]
        if not lo < u.lo < u.hi < hi:
            raise ValueError(f"wrong or duplicate branch {name}")
        if name == "back":
            if incidence(box, t, h, Q(1))[2].hi >= 0:
                raise ValueError("uncertain backside incidence")
        elif not physical(box, t, h, Q(1)):
            raise ValueError(f"uncertain aperture or incidence for {name}")
        boxes[name] = box
    return boxes


def classify(point, residual, boxes):
    """Count a hit only when the entire certified box is within tolerance."""
    if residual <= Q(1, 10**12):
        for name, box in boxes.items():
            delta = [interval-x for interval, x in zip(box, point, strict=True)]
            if all(i.mag() <= TOL for i in delta):
                return name
            if all(i.lo <= TOL and i.hi >= -TOL for i in delta):
                raise ValueError("ambiguous scoring tolerance")
    return "miss"


def read_row(line, expected):
    label, *fields = line.split()
    if label != expected or len(fields) != 5:
        raise ValueError("bad proposal record")
    # Ignore the numerical solver's residual, re-evaluate against exact inputs.
    return [Q(a) for a in fields[:4]]


def residual(point, t, h):
    return max(map(abs, focused(point, t, h)[0]))


# Separate stress cases chosen by a coarse search over initial conditions.
# Each start is held fixed while the target moves towards the fold.
PROBES = ((-14, 2), (13, 13), (7, 16))
OFFSETS = (Q(1031, 10400000), Q(1, 10**9))


def probe_stream():
    return "".join(f"{decimal(T0-e)} {decimal(H)} {decimal(Q(u, 100))} {decimal(Q(v, 100))}\n"
                   for e in OFFSETS for u, v in PROBES)


def compare_probes(output, selected):
    rows = output.splitlines()
    if len(rows) != len(OFFSETS)*len(PROBES)*len(BASELINES):
        raise ValueError("missing fixed-start trials")
    labels = {method: [[] for _ in PROBES] for method in BASELINES}
    it = iter(rows)
    for offset in OFFSETS:
        for i in range(len(PROBES)):
            for method in BASELINES:
                point = read_row(next(it), method)
                error = residual(point, T0-offset, H)
                labels[method][i].append(classify(point, error, selected[offset]))
    return labels


def benchmark(output, pairs, include_boxes=False, probes=None):
    output = output.splitlines()
    witnesses = []
    selected = {}
    if not pairs or len(output) != len(pairs)*6:
        raise ValueError("incomplete benchmark")
    rows = iter(output)
    counts = {method: dict.fromkeys((*BRANCHES, "miss"), 0) for method in BASELINES}
    near = {method: counts[method].copy() for method in BASELINES}
    small_miss = dict.fromkeys(BASELINES, 0)
    maxima = dict.fromkeys(("multi", "back", *BASELINES), Q(0))
    gap = Q(1)
    for t, h in pairs:
        candidates = {name: read_row(next(rows), name) for name in BRANCHES}
        boxes = certify(t, h, candidates)
        if h == H and T0-t in OFFSETS:
            selected[T0-t] = boxes
        if include_boxes:
            witnesses.append({"t": str(t), "h": str(h),
                              "centers": {k: list(map(str, v)) for k, v in candidates.items()}})
        gap = min(gap, boxes["twin"][2].lo - boxes["chief"][2].hi)
        for name, point in candidates.items():
            key = "back" if name == "back" else "multi"
            maxima[key] = max(maxima[key], residual(point, t, h))
        for method in BASELINES:
            point = read_row(next(rows), method)
            error = residual(point, t, h)
            maxima[method] = max(maxima[method], error)
            label = classify(point, error, boxes)
            counts[method][label] += 1
            if label == "miss" and error <= Q(1, 10**12):
                small_miss[method] += 1
            if T0-t < Q(1, 10**12):
                near[method][label] += 1
    if gap <= 2*TOL:
        raise ValueError("overlapping scoring tolerances")
    result = {
        "pairs": len(pairs), "physical": 3*len(pairs), "backside": len(pairs),
        "nearest_two_decades": near, "small_residual_misses": small_miss,
        "min_u_gap_floor_1e-12": int(gap*10**12), "single_start": counts,
        "max_abs_residual_ceil_1e-20": {k: -(-v*10**20 // 1) for k, v in maxima.items()},
    }
    if probes is not None:
        result["fixed_start"] = compare_probes(probes, selected)
    if include_boxes:
        result.update(radius=str(RADIUS), boxes=witnesses)
    return result
