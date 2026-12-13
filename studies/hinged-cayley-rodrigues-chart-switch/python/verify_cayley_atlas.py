#!/usr/bin/env python3
"""Exact rational certificate generator and verifier for the hinged Cayley atlas."""
import fractions
import hashlib
import json
import sys

Fraction = fractions.Fraction
SCHEMA = "cayley_atlas.v1"
RESULT_KEYS = [
    "inputs_sha256",
    "quaternion_cases",
    "orthogonality_entry_checks",
    "determinant_checks",
    "cayley_equation_entry_checks",
    "composition_pairs",
    "composition_entry_checks",
    "pigeonhole_cases",
    "antipodal_cases",
    "antipodal_exact_zero_defects",
    "hinged_norm_bound_violations",
    "binary64_scalar_loss_num",
    "binary64_scalar_loss_den",
    "binary64_volatile_k",
    "trajectory_steps",
    "chart0_steps",
    "chart1_steps",
    "active_chart_matrix_checks",
    "max_active_rodrigues_sq_num",
    "max_active_rodrigues_sq_den",
    "handoffs",
    "continuity_checks",
    "chatter_events",
    "singular_steps",
]


def fail(message):
    raise ValueError(message)


def qadd_mul(q1, q2):
    w1, x1, y1, z1 = q1
    w2, x2, y2, z2 = q2
    return (
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    )


def qnorm(q):
    return sum(v * v for v in q)


def rot_num(q):
    w, x, y, z = q
    return (
        (w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)),
        (2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)),
        (2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z),
    )


def mat_mul(a, b):
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3))
        for i in range(3)
    )


def mat_t(a):
    return tuple(tuple(a[j][i] for j in range(3)) for i in range(3))


def det3(m):
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def cayley_num(a, x, y, z):
    s = x * x + y * y + z * z
    return (
        (a * a - s + 2 * x * x, 2 * x * y - 2 * a * z, 2 * x * z + 2 * a * y),
        (2 * x * y + 2 * a * z, a * a - s + 2 * y * y, 2 * y * z - 2 * a * x),
        (2 * x * z - 2 * a * y, 2 * y * z + 2 * a * x, a * a - s + 2 * z * z),
    )


def cayley_minus_mat(q):
    w, x, y, z = q
    return (
        (w, z, -y),
        (-z, w, x),
        (y, -x, w),
    )


def cayley_plus_mat(q):
    w, x, y, z = q
    return (
        (w, -z, y),
        (z, w, -x),
        (-y, x, w),
    )


def hinge(q):
    w, x, y, z = q
    return (-x, w, -z, y)


def hinge_y(q):
    w, x, y, z = q
    return (-y, z, w, -x)


def hinge_z(q):
    w, x, y, z = q
    return (-z, -y, x, w)


def hinge_correct(m):
    return (
        (m[0][0], m[0][1], m[0][2]),
        (-m[1][0], -m[1][1], -m[1][2]),
        (-m[2][0], -m[2][1], -m[2][2]),
    )


def hinge_correct_y(m):
    return (
        (-m[0][0], -m[0][1], -m[0][2]),
        (m[1][0], m[1][1], m[1][2]),
        (-m[2][0], -m[2][1], -m[2][2]),
    )


def hinge_correct_z(m):
    return (
        (-m[0][0], -m[0][1], -m[0][2]),
        (-m[1][0], -m[1][1], -m[1][2]),
        (m[2][0], m[2][1], m[2][2]),
    )


def require_int(value, name):
    if type(value) is not int:
        fail(name + " is not an integer")
    return value


def exact_keys(obj, keys, name):
    if type(obj) is not dict or set(obj) != set(keys):
        fail(name + " has wrong keys")


def quaternion_list(value, width, name):
    if type(value) is not list or len(value) != width:
        fail(name + " has wrong length")
    out = []
    for item in value:
        if type(item) is not list or len(item) != 4:
            fail(name + " entry is not a quaternion")
        q = tuple(require_int(v, name + " component") for v in item)
        if qnorm(q) <= 0:
            fail(name + " contains a zero quaternion")
        if max(abs(v) for v in q) > 1000000:
            fail(name + " component outside the checked arithmetic envelope")
        out.append(q)
    return out


def inputs_from(cert):
    exact_keys(cert, ["schema_version", "inputs", "results", "mutations"], "certificate")
    if cert["schema_version"] != SCHEMA:
        fail("schema mismatch")
    exact_keys(cert["inputs"], ["quaternions", "composition_pairs", "blowup", "trajectory"], "inputs")
    inp = cert["inputs"]
    quats = quaternion_list(inp["quaternions"], 8, "quaternions")
    pairs_raw = inp["composition_pairs"]
    if type(pairs_raw) is not list or len(pairs_raw) != 6:
        fail("composition_pairs has wrong length")
    pairs = []
    for pair in pairs_raw:
        if type(pair) is not list or len(pair) != 2:
            fail("composition pair is not binary")
        pairs.append(tuple(quaternion_list(pair, 2, "composition pair")))
    exact_keys(inp["blowup"], ["k_min", "k_max", "volatile_k"], "blowup")
    blow = {k: require_int(inp["blowup"][k], "blowup parameter") for k in inp["blowup"]}
    if blow["k_min"] != 1 or blow["k_max"] != 16 or blow["volatile_k"] != 28:
        fail("blowup parameters differ from the certified experiment")
    traj = quaternion_list(inp["trajectory"], 256, "trajectory")
    digest = hashlib.sha256(json.dumps(inp, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    return quats, pairs, blow, traj, digest


def compute_results(quats, pairs, blow, traj, inputs_sha256):
    ortho_entries = 0
    det_checks = 0
    cayley_eq_entries = 0
    pigeon_cases = 0
    for q in quats:
        n = qnorm(q)
        m = rot_num(q)
        if cayley_num(q[0], q[1], q[2], q[3]) != m:
            fail("exact Cayley-Rodrigues numerator mismatch")
        qx = hinge(q)
        qy = hinge_y(q)
        qz = hinge_z(q)
        if (
            hinge_correct(cayley_num(qx[0], qx[1], qx[2], qx[3])) != m
            or hinge_correct_y(cayley_num(qy[0], qy[1], qy[2], qy[3])) != m
            or hinge_correct_z(cayley_num(qz[0], qz[1], qz[2], qz[3])) != m
        ):
            fail("four-chart hinged Cayley chart equivalence mismatch")
        lhs = mat_mul(cayley_minus_mat(q), m)
        plus = cayley_plus_mat(q)
        for i in range(3):
            for j in range(3):
                if lhs[i][j] != n * plus[i][j]:
                    fail("exact Cayley transform equation mismatch")
                cayley_eq_entries += 1
        gram = mat_mul(m, mat_t(m))
        for i in range(3):
            for j in range(3):
                want = n * n if i == j else 0
                if gram[i][j] != want:
                    fail("exact orthogonality replay mismatch")
                ortho_entries += 1
        if det3(m) != n * n * n:
            fail("exact determinant replay mismatch")
        det_checks += 1
        squares = [v * v for v in q]
        max_sq = max(squares)
        if 4 * max_sq < n or Fraction(n - max_sq, max_sq) > Fraction(3, 1):
            fail("four-chart pigeonhole failure")
        pigeon_cases += 1

    comp_entries = 0
    for q1, q2 in pairs:
        left = rot_num(qadd_mul(q1, q2))
        right = mat_mul(rot_num(q1), rot_num(q2))
        for i in range(3):
            for j in range(3):
                if left[i][j] != right[i][j]:
                    fail("exact composition replay mismatch")
                comp_entries += 1

    antipodal_cases = 0
    zero_defects = 0
    hinge_bound_violations = 0
    for k in range(blow["k_min"], blow["k_max"] + 1):
        q = (1, 2 ** k, 0, 0)
        n = qnorm(q)
        if Fraction(q[1] * q[1], q[0] * q[0]) != Fraction(4 ** k, 1):
            fail("primary antipodal growth mismatch")
        qh = hinge(q)
        nh = qnorm(qh)
        hn = qh[1] * qh[1] + qh[2] * qh[2] + qh[3] * qh[3]
        hd = qh[0] * qh[0]
        if Fraction(hn, hd) != Fraction(1, 4 ** k):
            fail("hinged antipodal contraction mismatch")
        if Fraction(hn, hd) > Fraction(1, 4):
            hinge_bound_violations += 1
        m = rot_num(q)
        gram = mat_mul(m, mat_t(m))
        exact_zero = True
        for i in range(3):
            for j in range(3):
                want = n * n if i == j else 0
                if gram[i][j] != want:
                    exact_zero = False
        if hinge_correct(cayley_num(qh[0], qh[1], qh[2], qh[3])) != m or nh != n:
            fail("hinged exact rotation mismatch")
        if exact_zero:
            zero_defects += 1
        antipodal_cases += 1

    kv = blow["volatile_k"]
    xv = float(2 ** kv)
    volatile_norm = 1.0 + xv * xv
    scalar_retained = volatile_norm != xv * xv
    loss = Fraction(0 if scalar_retained else 1, 1)

    state = 0
    chart0_steps = 0
    chart1_steps = 0
    active_matrix_checks = 0
    max_active_rodrigues_sq = Fraction(0, 1)
    handoffs = 0
    continuity = 0
    chatter = 0
    singular = 0
    last_handoff = -1000000
    for step, q in enumerate(traj):
        n = qnorm(q)
        w = q[0]
        if step == 0 and 4 * w * w < 3 * n:
            fail("initial chart state outside the hysteresis entrance band")
        old = state
        if state == 0 and 2 * w * w <= n:
            state = 1
        elif state == 1 and 4 * w * w >= 3 * n:
            state = 0
        m_exact = rot_num(q)
        if state != old:
            handoffs += 1
            if step == last_handoff + 1:
                chatter += 1
            last_handoff = step
            m0 = cayley_num(q[0], q[1], q[2], q[3])
            qh = hinge(q)
            m1 = hinge_correct(cayley_num(qh[0], qh[1], qh[2], qh[3]))
            if m0 != m1 or m0 != m_exact:
                fail("chart handoff continuity mismatch")
            continuity += 1
        if state == 0:
            chart0_steps += 1
            if q[0] == 0:
                singular += 1
            else:
                if cayley_num(q[0], q[1], q[2], q[3]) != m_exact:
                    fail("active chart 0 matrix replay mismatch")
                active_matrix_checks += 1
                r_sq = Fraction(n - q[0] * q[0], q[0] * q[0])
                if r_sq > max_active_rodrigues_sq:
                    max_active_rodrigues_sq = r_sq
        else:
            chart1_steps += 1
            qh = hinge(q)
            if qh[0] == 0:
                singular += 1
            else:
                if hinge_correct(cayley_num(qh[0], qh[1], qh[2], qh[3])) != m_exact:
                    fail("active chart 1 matrix replay mismatch")
                active_matrix_checks += 1
                r_sq = Fraction(n - qh[0] * qh[0], qh[0] * qh[0])
                if r_sq > max_active_rodrigues_sq:
                    max_active_rodrigues_sq = r_sq

    return {
        "inputs_sha256": inputs_sha256,
        "quaternion_cases": len(quats),
        "orthogonality_entry_checks": ortho_entries,
        "determinant_checks": det_checks,
        "cayley_equation_entry_checks": cayley_eq_entries,
        "composition_pairs": len(pairs),
        "composition_entry_checks": comp_entries,
        "pigeonhole_cases": pigeon_cases,
        "antipodal_cases": antipodal_cases,
        "antipodal_exact_zero_defects": zero_defects,
        "hinged_norm_bound_violations": hinge_bound_violations,
        "binary64_scalar_loss_num": loss.numerator,
        "binary64_scalar_loss_den": loss.denominator,
        "binary64_volatile_k": kv,
        "trajectory_steps": len(traj),
        "chart0_steps": chart0_steps,
        "chart1_steps": chart1_steps,
        "active_chart_matrix_checks": active_matrix_checks,
        "max_active_rodrigues_sq_num": max_active_rodrigues_sq.numerator,
        "max_active_rodrigues_sq_den": max_active_rodrigues_sq.denominator,
        "handoffs": handoffs,
        "continuity_checks": continuity,
        "chatter_events": chatter,
        "singular_steps": singular,
    }


def validate_results(cert):
    quats, pairs, blow, traj, digest = inputs_from(cert)
    got = compute_results(quats, pairs, blow, traj, digest)
    exact_keys(cert["results"], RESULT_KEYS, "results")
    if cert["results"] != got:
        fail("certificate results do not match independent exact replay")
    if got["hinged_norm_bound_violations"] != 0 or got["chatter_events"] != 0 or got["singular_steps"] != 0:
        fail("negative-control or hysteresis invariant failure")
    if got["active_chart_matrix_checks"] != got["trajectory_steps"]:
        fail("active chart coverage failure")
    if got["max_active_rodrigues_sq_den"] <= 0 or got["max_active_rodrigues_sq_num"] > 3 * got["max_active_rodrigues_sq_den"]:
        fail("active chart Rodrigues norm bound exceeded")
    if got["continuity_checks"] != got["handoffs"] or got["handoffs"] < 1:
        fail("handoff continuity coverage failure")
    return got


def mutation_path(obj, path):
    cur = obj
    for part in path[:-1]:
        if type(part) is str:
            if type(cur) is not dict or part not in cur:
                fail("mutation path missing object key")
            cur = cur[part]
        elif type(part) is int:
            if type(cur) is not list or part < 0 or part >= len(cur):
                fail("mutation path missing array index")
            cur = cur[part]
        else:
            fail("mutation path has invalid part")
    return cur


def clone_json(obj):
    return json.loads(json.dumps(obj, sort_keys=True, separators=(",", ":")))


def apply_mutation(cert, mutation):
    out = clone_json(cert)
    required = {"id", "class", "op", "path"}
    if type(mutation) is not dict or not required.issubset(set(mutation)) or not set(mutation).issubset(required | {"value", "amount"}):
        fail("mutation has wrong keys")
    if type(mutation["id"]) is not str or type(mutation["class"]) is not str:
        fail("mutation labels have wrong type")
    path = mutation["path"]
    if type(path) is not list or not path:
        fail("mutation path is empty")
    parent = mutation_path(out, path)
    leaf = path[-1]
    op = mutation["op"]
    if op == "increment":
        amount = mutation.get("amount")
        if type(amount) is not int or amount == 0:
            fail("invalid mutation increment")
        if type(leaf) is str:
            if type(parent) is not dict or leaf not in parent or type(parent[leaf]) is not int:
                fail("increment target missing")
            parent[leaf] += amount
        elif type(leaf) is int:
            if type(parent) is not list or leaf < 0 or leaf >= len(parent) or type(parent[leaf]) is not int:
                fail("increment target missing")
            parent[leaf] += amount
        else:
            fail("invalid increment path leaf")
    elif op in ("set", "rehash_set"):
        if "value" not in mutation:
            fail("set mutation missing value")
        if type(leaf) is str:
            if type(parent) is not dict or leaf not in parent:
                fail("set target missing")
            parent[leaf] = clone_json(mutation["value"])
        elif type(leaf) is int:
            if type(parent) is not list or leaf < 0 or leaf >= len(parent):
                fail("set target missing")
            parent[leaf] = clone_json(mutation["value"])
        else:
            fail("invalid set path leaf")
        if op == "rehash_set":
            try:
                quats, pairs, blow, traj, digest = inputs_from(out)
                out["results"] = compute_results(quats, pairs, blow, traj, digest)
            except (ValueError, TypeError, KeyError, IndexError, OverflowError):
                if type(out.get("inputs")) is dict and type(out.get("results")) is dict:
                    out["results"]["inputs_sha256"] = hashlib.sha256(
                        json.dumps(out["inputs"], sort_keys=True, separators=(",", ":")).encode("utf-8")
                    ).hexdigest()
    elif op == "flip_bool":
        if type(leaf) is str:
            if type(parent) is not dict or leaf not in parent or type(parent[leaf]) is not bool:
                fail("boolean target missing")
            parent[leaf] = not parent[leaf]
        else:
            fail("invalid boolean path leaf")
    else:
        fail("unknown mutation op")
    return out


def make_mutations(cert):
    muts = []

    def add(cls, op, path, value=None, amount=None):
        m = {"id": cls + "-" + str(len([x for x in muts if x["class"] == cls])).zfill(2), "class": cls, "op": op, "path": path}
        if value is not None:
            m["value"] = value
        if amount is not None:
            m["amount"] = amount
        muts.append(m)

    for i in range(12):
        add("schema_version", "set", ["schema_version"], value="forged-schema-" + str(i))
    for i in range(12):
        q = i % 8
        component = i % 4
        add("input_quaternion", "increment", ["inputs", "quaternions", q, component], amount=1 + (i % 3))
    for i in range(12):
        pair = i % 6
        side = i % 2
        component = (i + 1) % 4
        add("composition_input", "increment", ["inputs", "composition_pairs", pair, side, component], amount=-(1 + (i % 2)))
    for i in range(12):
        step = (17 * i + 3) % 256
        component = i % 4
        add("trajectory_input", "increment", ["inputs", "trajectory", step, component], amount=1)
    blow_keys = ["k_min", "k_max", "volatile_k"]
    for i in range(12):
        add("blowup_parameter", "increment", ["inputs", "blowup", blow_keys[i % 3]], amount=1 + (i % 2))
    scalar_keys = [k for k in RESULT_KEYS if type(cert["results"][k]) is int]
    for i in range(12):
        key = scalar_keys[(5 * i + 1) % len(scalar_keys)]
        delta = 1 if i % 2 == 0 else -1
        add("result_scalar", "increment", ["results", key], amount=delta)
    for i in range(12):
        key = scalar_keys[(7 * i + 2) % len(scalar_keys)]
        add("result_forgery", "set", ["results", key], value=cert["results"][key] + 2 + i)

    semantic_cases = [
        (["inputs", "trajectory", 128], [0, 0, 256, 0]),
        (["inputs", "trajectory", 128], [0, 0, 0, 256]),
        (["inputs", "trajectory", 100], [0, 0, 1, 1]),
        (["inputs", "trajectory", 200], [0, 0, -5, 12]),
        (["inputs", "trajectory", 65], [512, 256, 18, -8]),
        (["inputs", "trajectory", 240], [0, 256, 2, 13]),
        (["inputs", "trajectory", 0], [0, 256, 24, -16]),
        (["inputs", "trajectory", 100], [10, 10, 100, 100]),
        (["inputs", "quaternions", 0], [0, 0, 0, 0]),
        (["inputs", "composition_pairs", 0, 0], [0, 0, 0, 0]),
        (["inputs", "trajectory", 10], [0, 0, 0, 0]),
        (["inputs", "quaternions", 1], [1000001, 0, 0, 0]),
    ]
    for path, value in semantic_cases:
        add("semantic_invariant", "rehash_set", path, value=value)
    return muts


def base_certificate():
    quats = [
        [1, 0, 0, 0],
        [1, 1, 1, 1],
        [2, 1, -1, 3],
        [3, -2, 5, 7],
        [0, 1, 0, 0],
        [1, 256, 0, 0],
        [-3, 4, -5, 6],
        [7, -8, 9, -10],
    ]
    qv = [tuple(q) for q in quats]
    pairs = [
        [qv[1], qv[2]],
        [qv[2], qv[3]],
        [qv[4], qv[5]],
        [qv[6], qv[7]],
        [qv[1], qv[4]],
        [qv[3], qv[6]],
    ]
    traj = []
    for i in range(256):
        traj.append([512 - 4 * i, 256, 24 - (3 * i) // 32, -16 + i // 8])
    cert = {
        "schema_version": SCHEMA,
        "inputs": {
            "quaternions": quats,
            "composition_pairs": [[list(a), list(b)] for a, b in pairs],
            "blowup": {"k_min": 1, "k_max": 16, "volatile_k": 28},
            "trajectory": traj,
        },
        "results": {},
        "mutations": [],
    }
    qs, ps, blow, tr, digest = inputs_from(cert)
    cert["results"] = compute_results(qs, ps, blow, tr, digest)
    cert["mutations"] = make_mutations(cert)
    return cert


def validate_certificate(cert, with_mutants=True):
    got = validate_results(cert)
    muts = cert.get("mutations")
    if type(muts) is not list:
        fail("mutations is not a list")
    if with_mutants:
        if len(muts) < 96:
            fail("mutation suite too small")
        classes = set()
        ids = set()
        for mut in muts:
            required = {"id", "class", "op", "path"}
            if type(mut) is not dict or not required.issubset(set(mut)) or not set(mut).issubset(required | {"value", "amount"}):
                fail("mutation has wrong keys")
            if mut["id"] in ids:
                fail("duplicate mutation id")
            ids.add(mut["id"])
            classes.add(mut["class"])
        if len(classes) < 8:
            fail("mutation class coverage too small")
    return got


def canonical_json(obj):
    return json.dumps(obj, sort_keys=True, indent=2, separators=(",", ": ")) + "\n"


def run(cert_path, write_mode=False):
    if write_mode:
        cert = base_certificate()
        validate_certificate(cert)
        data = canonical_json(cert)
        with open(cert_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(data)
    with open(cert_path, "rb") as fh:
        raw = fh.read()
    parsed = json.loads(raw.decode("utf-8"))
    got = validate_certificate(parsed)
    tested = 0
    rejected = 0
    for mutation in parsed["mutations"]:
        tested += 1
        forged = apply_mutation(parsed, mutation)
        try:
            validate_certificate(forged, with_mutants=False)
        except (ValueError, TypeError, KeyError, IndexError, OverflowError):
            rejected += 1
    false_accepts = tested - rejected
    if tested < 96 or false_accepts != 0:
        fail("forgery suite did not reject every mutant")
    sha = hashlib.sha256(raw).hexdigest()
    lines = [
        "cayley_atlas_certification=PASS",
        "schema=" + SCHEMA,
        "quaternion_cases=" + str(got["quaternion_cases"]),
        "orthogonality_entry_checks=" + str(got["orthogonality_entry_checks"]),
        "determinant_checks=" + str(got["determinant_checks"]),
        "cayley_equation_entry_checks=" + str(got["cayley_equation_entry_checks"]),
        "composition_pairs=" + str(got["composition_pairs"]),
        "composition_entry_checks=" + str(got["composition_entry_checks"]),
        "pigeonhole_cases=" + str(got["pigeonhole_cases"]),
        "antipodal_cases=" + str(got["antipodal_cases"]),
        "antipodal_exact_zero_defects=" + str(got["antipodal_exact_zero_defects"]),
        "hinged_norm_bound_violations=" + str(got["hinged_norm_bound_violations"]),
        "binary64_volatile_k=" + str(got["binary64_volatile_k"]),
        "binary64_scalar_loss=" + str(got["binary64_scalar_loss_num"]) + "/" + str(got["binary64_scalar_loss_den"]),
        "trajectory_steps=" + str(got["trajectory_steps"]),
        "chart0_steps=" + str(got["chart0_steps"]),
        "chart1_steps=" + str(got["chart1_steps"]),
        "active_chart_matrix_checks=" + str(got["active_chart_matrix_checks"]),
        "max_active_rodrigues_sq=" + str(got["max_active_rodrigues_sq_num"]) + "/" + str(got["max_active_rodrigues_sq_den"]),
        "handoffs=" + str(got["handoffs"]),
        "continuity_checks=" + str(got["continuity_checks"]),
        "chatter_events=" + str(got["chatter_events"]),
        "singular_steps=" + str(got["singular_steps"]),
        "mutants_tested=" + str(tested),
        "mutants_rejected=" + str(rejected),
        "mutant_false_accepts=" + str(false_accepts),
        "certificate_sha256=" + sha,
    ]
    return "\n".join(lines) + "\n"


def main(argv):
    cert_path = "certificate.json"
    write_mode = False
    pos_args = []
    for arg in argv[1:]:
        if arg == "--write":
            if write_mode:
                sys.stderr.write("usage: verify_cayley_atlas.py [--write] [certificate.json]\n")
                return 2
            write_mode = True
        elif arg.startswith("-"):
            sys.stderr.write("usage: verify_cayley_atlas.py [--write] [certificate.json]\n")
            return 2
        else:
            pos_args.append(arg)
    if len(pos_args) > 1:
        sys.stderr.write("usage: verify_cayley_atlas.py [--write] [certificate.json]\n")
        return 2
    if len(pos_args) == 1:
        cert_path = pos_args[0]
    try:
        sys.stdout.write(run(cert_path, write_mode=write_mode))
    except (ValueError, TypeError, KeyError, IndexError, OverflowError, OSError) as exc:
        sys.stderr.write("cayley_atlas_certification=FAIL: " + str(exc) + "\n")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
