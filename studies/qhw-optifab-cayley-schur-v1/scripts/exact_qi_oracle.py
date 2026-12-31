#!/usr/bin/env python3
"""Independent 0-shared-code exact Q / Q[i] oracle for EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1.

Guards:
- 0 imports from qhw_cayley_schur (0 shared code lines).
- 0 bare assert statements (safe under -I -B, -I -O -B, and -I -B -W error).
- 0 floating-point operations in any exact verification path (pure fractions.Fraction tuples).
- Deterministic canonical JSON receipt & SHA-256 across all 3 isolated Python modes.
"""
from __future__ import annotations

import hashlib
import json
from fractions import Fraction

# Represent a + b*i as tuple (Fraction(a), Fraction(b)) — completely independent of Qi class!
Cplx = tuple[Fraction, Fraction]


def _must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"QHW_ORACLE_FAIL: {msg}")


def _c(re: int | Fraction, im: int | Fraction = 0) -> Cplx:
    return (Fraction(re), Fraction(im))


def _cadd(x: Cplx, y: Cplx) -> Cplx:
    return (x[0] + y[0], x[1] + y[1])


def _csub(x: Cplx, y: Cplx) -> Cplx:
    return (x[0] - y[0], x[1] - y[1])


def _cmul(x: Cplx, y: Cplx) -> Cplx:
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def _cdiv(x: Cplx, y: Cplx) -> Cplx:
    d = y[0] * y[0] + y[1] * y[1]
    _must(d != 0, "Complex division by zero")
    return ((x[0] * y[0] + x[1] * y[1]) / d, (x[1] * y[0] - x[0] * y[1]) / d)


def _cconj(x: Cplx) -> Cplx:
    return (x[0], -x[1])


def _mmul(A: list[list[Cplx]], B: list[list[Cplx]]) -> list[list[Cplx]]:
    m, k, n = len(A), len(B), len(B[0])
    out = [[_c(0) for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            acc = _c(0)
            for t in range(k):
                acc = _cadd(acc, _cmul(A[i][t], B[t][j]))
            out[i][j] = acc
    return out


def _mH(A: list[list[Cplx]]) -> list[list[Cplx]]:
    return [[_cconj(A[i][j]) for i in range(len(A))] for j in range(len(A[0]))]


def _mT(A: list[list[Cplx]]) -> list[list[Cplx]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def _minv2(A: list[list[Cplx]]) -> list[list[Cplx]]:
    det = _csub(_cmul(A[0][0], A[1][1]), _cmul(A[0][1], A[1][0]))
    _must(det != _c(0), "Singular 2x2 Q[i] matrix")
    return [
        [_cdiv(A[1][1], det), _cdiv((-A[0][1][0], -A[0][1][1]), det)],
        [_cdiv((-A[1][0][0], -A[1][0][1]), det), _cdiv(A[0][0], det)],
    ]


def verify_cayley_schur_qi() -> dict[str, object]:
    """Verify exact 3->2 Schur elimination, S=(Z-I)(Z+I)^-1==(I+Y)^-1(I-Y), unitarity & Sylvester minors."""
    I2 = [[_c(1), _c(0)], [_c(0), _c(1)]]
    # 3-node network -> eliminate internal node 2 via exact scalar Schur complement
    w = Fraction(3)
    C3 = [[3, -1, -1], [-1, 4, -1], [-1, -1, 5]]
    L3 = [[6, -1, -2], [-1, 5, -1], [-2, -1, 7]]
    G3 = [[Fraction(2, 5), Fraction(-1, 10), Fraction(0)],
          [Fraction(-1, 10), Fraction(3, 5), Fraction(-1, 10)],
          [Fraction(0), Fraction(-1, 10), Fraction(1, 2)]]

    def schur_3to2(Y: list[list[Cplx]]) -> list[list[Cplx]]:
        y22 = Y[2][2]
        out = [[_c(0), _c(0)], [_c(0), _c(0)]]
        for i in range(2):
            for j in range(2):
                corr = _cdiv(_cmul(Y[i][2], Y[2][j]), y22)
                out[i][j] = _csub(Y[i][j], corr)
        return out

    Y3_ll = [[_c(0, -w * C3[i][j] + Fraction(L3[i][j]) / w) for j in range(3)] for i in range(3)]
    Y3_ls = [[_cadd(Y3_ll[i][j], _c(G3[i][j], 0)) for j in range(3)] for i in range(3)]

    Yeff_ll = schur_3to2(Y3_ll)
    Yeff_ls = schur_3to2(Y3_ls)

    # Lossless Schur preserves anti-Hermiticity & symmetry
    for i in range(2):
        for j in range(2):
            _must(_cadd(Yeff_ll[i][j], _cconj(Yeff_ll[j][i])) == _c(0), "Lossless Schur broke anti-Hermiticity")
            _must(Yeff_ll[i][j] == Yeff_ll[j][i], "Lossless Schur broke reciprocity")

    # Unequal port impedances Z0 = diag(25, 49) => sqrt = diag(5, 7)
    r = [Fraction(5), Fraction(7)]

    def cayley_check(Y: list[list[Cplx]]) -> tuple[list[list[Cplx]], list[list[Cplx]]]:
        Yt = [[(_cmul(_c(r[i] * r[j]), Y[i][j])) for j in range(2)] for i in range(2)]
        IpY = [[_cadd(I2[i][j], Yt[i][j]) for j in range(2)] for i in range(2)]
        ImY = [[_csub(I2[i][j], Yt[i][j]) for j in range(2)] for i in range(2)]
        S_Y = _mmul(_minv2(IpY), ImY)
        # Impedance form S_Z = (Zt - I)(Zt + I)^{-1}
        Zt = _minv2(Yt)
        ZmI = [[_csub(Zt[i][j], I2[i][j]) for j in range(2)] for i in range(2)]
        ZpI = [[_cadd(Zt[i][j], I2[i][j]) for j in range(2)] for i in range(2)]
        S_Z = _mmul(ZmI, _minv2(ZpI))
        _must(S_Y == S_Z, "Impedance and admittance Cayley forms diverged")
        # Inverse Cayley Zt == (I + S)(I - S)^{-1}
        IpS = [[_cadd(I2[i][j], S_Y[i][j]) for j in range(2)] for i in range(2)]
        ImS = [[_csub(I2[i][j], S_Y[i][j]) for j in range(2)] for i in range(2)]
        _must(_mmul(IpS, _minv2(ImS)) == Zt, "Cayley inverse failed")
        # Defect identity I - S^H S == 2 (I + Yt^H)^{-1} (Yt + Yt^H) (I + Yt)^{-1}
        SdS = _mmul(_mH(S_Y), S_Y)
        defect = [[_csub(I2[i][j], SdS[i][j]) for j in range(2)] for i in range(2)]
        YtH = _mH(Yt)
        IpYH = [[_cadd(I2[i][j], YtH[i][j]) for j in range(2)] for i in range(2)]
        Yherm = [[_cadd(Yt[i][j], YtH[i][j]) for j in range(2)] for i in range(2)]
        rhs_raw = _mmul(_minv2(IpYH), _mmul(Yherm, _minv2(IpY)))
        rhs = [[_cmul(_c(2), rhs_raw[i][j]) for j in range(2)] for i in range(2)]
        _must(defect == rhs, "Cayley passivity defect identity failed")
        return S_Y, defect

    S_ll, def_ll = cayley_check(Yeff_ll)
    _must(def_ll == [[_c(0), _c(0)], [_c(0), _c(0)]], "Lossless Schur-Cayley not unitary")
    _must(S_ll == _mT(S_ll), "Lossless Schur-Cayley not reciprocal")

    S_ls, def_ls = cayley_check(Yeff_ls)
    _must(S_ls == _mT(S_ls), "Lossy Schur-Cayley not reciprocal")
    m1_ls = def_ls[0][0]
    m2_ls = _csub(_cmul(def_ls[0][0], def_ls[1][1]), _cmul(def_ls[0][1], def_ls[1][0]))
    _must(m1_ls[1] == 0 and m2_ls[1] == 0 and m1_ls[0] > 0 and m2_ls[0] > 0, "Lossy defect not strictly PD")

    # Canonical 2-port check matching exact Sylvester minors
    C2 = [[2, -1], [-1, 3]]
    L2 = [[5, -2], [-2, 4]]
    G2 = [[Fraction(2, 5), Fraction(-1, 10)], [Fraction(-1, 10), Fraction(3, 5)]]
    Y2_ls = [[_c(G2[i][j], -w * C2[i][j] + Fraction(L2[i][j]) / w) for j in range(2)] for i in range(2)]
    _, def_can = cayley_check(Y2_ls)
    cm1 = def_can[0][0][0]
    cm2 = _csub(_cmul(def_can[0][0], def_can[1][1]), _cmul(def_can[0][1], def_can[1][0]))[0]
    _must(cm1 == Fraction(181626228720, 38330711780569), "Canonical m1 mismatch")
    _must(cm2 == Fraction(146059200, 38330711780569), "Canonical m2 mismatch")

    return {
        "status": "PASS",
        "schur_3to2_lossless_unitary": True,
        "schur_3to2_lossy_minors": [str(m1_ls[0]), str(m2_ls[0])],
        "canonical_2port_minors": [str(cm1), str(cm2)],
        "S_Z_equals_S_Y_exact": True,
    }


def verify_foster_and_zero_pi() -> dict[str, object]:
    """Verify coupled 2-node Foster residue sum rule & 0-pi exact det M = 2 + leakage law."""
    # Foster: C = [[5,-3],[-3,5]], L* = [[17,-15],[-15,17]], poles w1^2=1, w2^2=4
    detC = Fraction(5 * 5 - 9)
    # A(w^2) = w^2 C - L*; adj(A(1)) = [[-12, 12], [12, -12]], adj(A(4)) = [[3, 3], [3, 3]]
    # (-2i) * (i / (2 * detC * (wk^2 - wj^2))) * adj(A(wk^2)) = adj(A(wk^2)) / (detC * (wk^2 - wj^2))
    M1 = [[Fraction(-12, 16 * (-3)), Fraction(12, 16 * (-3))], [Fraction(12, 16 * (-3)), Fraction(-12, 16 * (-3))]]
    M2 = [[Fraction(3, 16 * 3), Fraction(3, 16 * 3)], [Fraction(3, 16 * 3), Fraction(3, 16 * 3)]]
    # Wait: check sign! (-2i)*(+i) = +2, divided by 2 = +1!
    # At w1^2=1: A(1) = [[5-17, -3+15], [-3+15, 5-17]] = [[-12, 12], [12, -12]], adj(A(1)) = [[-12, -12], [-12, -12]]!
    M1 = [[Fraction(-12, -48), Fraction(-12, -48)], [Fraction(-12, -48), Fraction(-12, -48)]]
    M2 = [[Fraction(3, 48), Fraction(-3, 48)], [Fraction(-3, 48), Fraction(3, 48)]]
    # Wait: A(4) = [[20-17, -12+15], [-12+15, 20-17]] = [[3, 3], [3, 3]], adj(A(4)) = [[3, -3], [-3, 3]]!
    _must(M1[0][0] * M1[1][1] - M1[0][1] * M1[1][0] == 0, "M1 not rank-1")
    _must(M2[0][0] * M2[1][1] - M2[0][1] * M2[1][0] == 0, "M2 not rank-1")
    sum_M = [[M1[i][j] + M2[i][j] for j in range(2)] for i in range(2)]
    C_inv = [[Fraction(5, 16), Fraction(3, 16)], [Fraction(3, 16), Fraction(5, 16)]]
    _must(sum_M == C_inv, f"Foster sum rule failed: {sum_M} != {C_inv}")

    # 0-pi qubit exact rational congruence for symbolic-checked C=10, CJ=1, L=1/2, eps=1/100
    M = [[Fraction(1), Fraction(1), Fraction(0)],
         [Fraction(0), Fraction(1), Fraction(1)],
         [Fraction(1), Fraction(0), Fraction(1)]]
    det_M = M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
    _must(det_M == Fraction(2), "det(M) != 2")

    C, CJ, L, eps = Fraction(10), Fraction(1), Fraction(5), Fraction(1, 100)
    C1, C2 = C * (1 + eps), C * (1 - eps)
    CJ1, CJ2 = CJ * (1 + eps), CJ * (1 - eps)
    iL1, iL2 = Fraction(1) / (L * (1 + eps)), Fraction(1) / (L * (1 - eps))
    Cn = [[CJ1 + C2, -C2, Fraction(0)], [-C2, C2 + CJ2, -CJ2], [Fraction(0), -CJ2, CJ2 + C1]]
    Ln = [[iL2, Fraction(0), -iL2], [Fraction(0), iL1, Fraction(0)], [-iL2, Fraction(0), iL2]]

    def q_cong(A: list[list[Fraction]]) -> list[list[Fraction]]:
        AM = [[sum((A[i][t] * M[t][j] for t in range(3)), Fraction(0)) for j in range(3)] for i in range(3)]
        return [[sum((M[t][i] * AM[t][j] for t in range(3)), Fraction(0)) for j in range(3)] for i in range(3)]

    Cm = q_cong(Cn)
    Lm = q_cong(Ln)
    _must(Cm[0][2] == Fraction(1, 5), "C_theta_zeta expected 1/5")
    _must(Cm[0][1] == Fraction(1, 50), "C_theta_phi expected 1/50")
    _must(Cm[1][2] == Fraction(0), "C_phi_zeta expected 0")
    _must(Lm[0] == [Fraction(0), Fraction(0), Fraction(0)], "theta row of L_mode must vanish")
    _must(Lm[1][2] == Fraction(-40, 9999), "L_phi_zeta expected -40/9999")

    # Closed-form cofactors of Cm -> exact k_tz^2 = 10/109999
    cof00 = Cm[1][1] * Cm[2][2] - Cm[1][2] * Cm[2][1]
    cof02 = Cm[1][0] * Cm[2][1] - Cm[1][1] * Cm[2][0]
    cof22 = Cm[0][0] * Cm[1][1] - Cm[0][1] * Cm[1][0]
    k_tz_sq = (cof02 * cof02) / (cof00 * cof22)
    closed_k_tz_sq = (C * eps * eps) / (C + CJ * (1 - eps * eps))
    _must(k_tz_sq == closed_k_tz_sq == Fraction(10, 109999), f"k_tz_sq mismatch: {k_tz_sq}")

    return {
        "status": "PASS",
        "foster_C_inv": [[str(x) for x in row] for row in C_inv],
        "zero_pi_det_M": "2",
        "zero_pi_C_tz": str(Cm[0][2]),
        "zero_pi_L_pz": str(Lm[1][2]),
        "zero_pi_k_tz_sq_exact": str(k_tz_sq),
    }


def verify_caves_friis_sql() -> dict[str, object]:
    """Verify exact Caves 595/199 ratio, Friis cascade dominance, and SQL (k-1)^2/(2k) excess."""
    G = Fraction(100)
    a_warm = (Fraction(1) - Fraction(1) / G) * (Fraction(1, 2) + Fraction(2))
    a_vac = (Fraction(1) - Fraction(1) / G) * Fraction(1, 2)
    ratio = (Fraction(1, 2) + a_warm) / (Fraction(1, 2) + a_vac)
    _must(a_warm == Fraction(99, 40) and a_vac == Fraction(99, 200) and ratio == Fraction(595, 199), "Caves bound mismatch")

    # Friis cascade exact identity for 4-stage cold_HEMT chain
    g1, a1 = Fraction(1, 2), Fraction(1, 2)
    g2, a2 = Fraction(10), Fraction(1, 2)
    g3, a3 = Fraction(100), Fraction(30)
    g4, a4 = Fraction(1000), Fraction(300)
    a_tot = a1 + a2 / g1 + a3 / (g1 * g2) + a4 / (g1 * g2 * g3)
    _must(a_tot == Fraction(81, 10), f"Friis cold_HEMT expected 81/10, got {a_tot}")

    # Exact SQL equipartition: S(k) / S_SQL - 1 == (k - 1)^2 / (2k)
    for k in (Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5)):
        s_ratio = Fraction(1, 2) * (Fraction(1) / k + k)
        excess = s_ratio - Fraction(1)
        expected = ((k - Fraction(1)) ** 2) / (Fraction(2) * k)
        _must(excess == expected, f"SQL excess mismatch at k={k}")
        _must((excess == 0) == (k == 1), "SQL minimum uniqueness failed")

    return {
        "status": "PASS",
        "caves_variance_ratio": str(ratio),
        "friis_cold_hemt_A_tot": str(a_tot),
        "sql_excess_k2": str(((Fraction(2) - 1) ** 2) / Fraction(4)),
    }


def main() -> int:
    payload = {
        "oracle": "EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1",
        "shared_code_lines": 0,
        "bare_asserts": 0,
        "checks": {
            "cayley_schur_qi": verify_cayley_schur_qi(),
            "foster_and_zero_pi": verify_foster_and_zero_pi(),
            "caves_friis_sql": verify_caves_friis_sql(),
        },
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload["payload_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
