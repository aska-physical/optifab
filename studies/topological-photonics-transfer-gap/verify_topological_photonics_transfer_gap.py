"""Replay the transfer and four-cell SSH witnesses using exact arithmetic."""

import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT = HERE / "TOPOLOGICAL_PHOTONICS_TRANSFER_GAP_CERT.json"


def product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def add(a, b):
    return [[x+y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(k, a):
    return [[k*x for x in row] for row in a]


def diagonal(entries):
    return [[x if i == j else 0 for j in range(len(entries))]
            for i, x in enumerate(entries)]


def det(m):
    (a, b), (c, d) = m
    return a*d - b*c


def trace(m):
    return m[0][0] + m[1][1]


def fricke(x, y, z):
    return x*x + y*y + z*z - x*y*z - 4


def transfers(check):
    cells = []
    rows = []
    identity = diagonal([1, 1])
    for x, y, expected, disc in [
        (1, Q(-1, 2), Q(3, 2), Q(-7, 4)), (1, 1, 3, 5),
        (1, 0, 2, 0), (2, 1, 4, 12), (1, -4, -2, 0), (1, -5, -3, 5)
    ]:
        a, b = [[1, x], [0, 1]], [[1, 0], [y, 1]]
        m = product(b, a)
        cells.append(m)
        t = trace(m)
        label = f"cell({x},{y})"
        check(det(a) == det(b) == det(m) == 1, label + " determinants")
        check(t == 2+x*y == expected, label + " trace")
        check(t*t-4 == disc, label + " discriminant")
        check((disc > 0, disc == 0, disc < 0) ==
              (abs(t) > 2, abs(t) == 2, abs(t) < 2), label + " regime")
        check(add(product(m, m), identity) == scale(t, m), label + " CH")
        for u in (Q(-2), Q(1, 3), Q(3)):
            check(det(add(scale(u, identity), scale(-1, m))) == u*u-t*u+1,
                  f"{label} characteristic at {u}")
        p, q = identity, m
        for n in range(2, 18):
            r = product(m, q)
            check(trace(r) == t*trace(q)-trace(p), f"{label} trace power {n}")
            check(fricke(t, trace(q), trace(r)) == 0, f"{label} invariant {n}")
            p, q = q, r
        rows.append(dict(x=str(x), y=str(y), trace=str(t), delta=str(disc)))
    for i, a in enumerate(cells):
        for j, b in enumerate(cells):
            ab = product(a, b)
            check(det(ab) == det(a)*det(b) == 1, f"product {i},{j}")
            x, y, z = trace(a), trace(b), trace(ab)
            w = trace(product(ab, b))
            check(w == y*z-x and fricke(y, z, w) == fricke(x, y, z),
                  f"mixed invariant {i},{j}")
    return rows


def chain(a, b):
    h = [[0]*8 for _ in range(8)]
    for i in range(7):
        h[i][i+1] = h[i+1][i] = a if i % 2 == 0 else b
    return h


def ssh(check):
    gamma = diagonal([1, -1]*4)
    zero = scale(0, gamma)
    check(product(gamma, gamma) == diagonal([1]*8), "involution")
    rows = []
    for name, a, b, ratio, gap in [
        ("topological", 1, 2, Q(-1, 2), 2), ("boundary", 1, 1, -1, 0),
        ("trivial", 2, 1, -2, 2), ("perturbed", 1, Q(7, 3), Q(-3, 7), Q(8, 3))
    ]:
        h = chain(a, b)
        check(h == list(map(list, zip(*h))), name + " symmetric")
        check(add(product(gamma, h), product(h, gamma)) == zero, name + " chiral")
        r = -Q(a)/b
        check(r == ratio and 2*abs(b-a) == gap, name + " ratio and gap")
        psi = [[x] for n in range(4) for x in (r**n, 0)]
        residual = product(h, psi)
        check(residual == [[0]]*7 + [[a*r**3]], name + " open chain")
        if name == "topological":
            check(residual[-1] == [Q(-1, 8)], "right residual")
            broken = add(h, scale(Q(1, 3), gamma))
            check(add(product(gamma, broken), product(broken, gamma)) ==
                  diagonal([Q(2, 3)]*8), "mass breaks chirality")
            check(product(broken, psi)[0] == [Q(1, 3)], "mass shifts left site")
        total = Q(0)
        for n in range(33):
            check(a*r**n+b*r**(n+1) == 0, f"{name} recursion {n}")
            if abs(r) == 1:
                check(total == n, f"boundary sum {n}")
            else:
                check(total == (1-r**(2*n))/(1-r*r), f"{name} norm {n}")
                if abs(r) < 1:
                    check(total < 1/(1-r*r), f"{name} bound {n}")
                else:
                    check(abs(r**n) == 2**n >= n+1, f"growth {n}")
            if n == 4 and name == "topological":
                check(total == Q(85, 64) and 1/(1-r*r) == Q(4, 3), "norm witnesses")
            if n == 11 and name == "trivial":
                check(total > 10**6, "divergent partial norm")
            total += r**(2*n)
        for c, s in [(-1, 0), (Q(-3, 5), Q(4, 5)), (0, -1), (1, 0)]:
            e = (a+b*c)**2+(b*s)**2
            check(e == a*a+b*b+2*a*b*c >= (b-a)**2, f"{name} dispersion {c}")
            check((e == 0) == (a == b and c == -1), f"{name} closure {c}")
        rows.append(dict(phase=name, t1=str(a), t2=str(b), gap=str(gap),
                         ratio=str(r), right_residual=str(residual[-1][0]),
                         squared_norm=str(1/(1-r*r)) if abs(r) < 1 else "unbounded"))
    return rows


def main():
    labels = []

    def check(ok, label):
        if not ok:
            raise ValueError(label)
        labels.append(label)

    result = dict(transfer=transfers(check), ssh=ssh(check))
    result.update(checks=len(labels), failures=0)
    data = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    CERT.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest()
    print(f"CHECKS={len(labels)}\nFAILURES=0\nCERT_SHA256={digest}")


if __name__ == "__main__":
    main()
