#!/usr/bin/env python3
"""Exact Q and Gaussian-rational Q[i] certifier for EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1.

Covers five interlocking physical-hardware certification layers in exact arithmetic:
  1. Complex Q[i] Schur-Complement Admittance Elimination:
       Y_eff = Y_PP - Y_PI Y_II^{-1} Y_IP
     preserving reciprocity (Y = Y^T), lossless anti-Hermiticity (Y^H = -Y),
     and strict passivity (Re(Y) > 0 -> Re(Y_eff) > 0 via exact Sylvester minors).
  2. Exact Q[i] Matrix Cayley Scattering Transform (impedance & admittance forms):
       S = (Z - I)(Z + I)^{-1} = (I - Y)(I + Y)^{-1} = (I + Y)^{-1}(I - Y)
     with exact unequal port impedances Z0 = diag(r_k^2), exact unitarity defect
       I - S^H S = 2 (I + Y^H)^{-1} (Y + Y^H) (I + Y)^{-1},
     and exact Cayley inversion (I + S)(I - S)^{-1} = Z.
  3. Exact Foster Reactance Residue Sum Rule & Driving-Point Slope Monotonicity:
       sum_k (-2i) Res_{w_k} Z(w) = C^{-1},  det(Res_{w_k} Z) = 0,  X'(w) > 0.
  4. Exact 0-pi Qubit Mode Decoupling (det M = 2) & Fabrication-Tolerance Certifier:
       M^T C M = diag(2(C+C_J), 2C_J, 2C),  M^T L* M = diag(0, 2/L, 2/L)
     and exact closed-form kinetic leakage under symmetric mismatch eps_C = eps_J = eps:
       k_{theta,zeta}^2 = C * eps^2 / (C + C_J * (1 - eps^2)),
       (M^T L* M)_{phi,zeta} = -2 * eps_L / (L * (1 - eps_L^2)),
     plus inverse fabrication-budget certification eps^2 <= (C+C_J) k_max^2 / (C + C_J k_max^2).
  5. Exact Caves Quantum-Limit Amplifier Noise (595/199), 4-Stage Friis Cryo-Readout
     Cascade, and Standard Quantum Limit Equipartition Excess (k-1)^2 / (2k).

Guards:
- Pure Python stdlib only (fractions.Fraction, hashlib, json, math, argparse).
- Zero bare assert statements (safe under -I -B, -I -O -B, and -I -B -W error).
- Strict zero-copy clean-room implementation.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Sequence


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# Exact Gaussian Rational Field Q[i]
# ---------------------------------------------------------------------------

class Qi:
    """Exact Gaussian rational a + b*i with a, b in Q."""
    __slots__ = ("re", "im")

    def __init__(self, re: int | Fraction, im: int | Fraction = 0) -> None:
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, other: Qi | int | Fraction) -> Qi:
        o = other if isinstance(other, Qi) else Qi(other, 0)
        return Qi(self.re + o.re, self.im + o.im)

    def __sub__(self, other: Qi | int | Fraction) -> Qi:
        o = other if isinstance(other, Qi) else Qi(other, 0)
        return Qi(self.re - o.re, self.im - o.im)

    def __neg__(self) -> Qi:
        return Qi(-self.re, -self.im)

    def __mul__(self, other: Qi | int | Fraction) -> Qi:
        o = other if isinstance(other, Qi) else Qi(other, 0)
        return Qi(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, other: Qi | int | Fraction) -> Qi:
        o = other if isinstance(other, Qi) else Qi(other, 0)
        denom = o.re * o.re + o.im * o.im
        if denom == 0:
            raise ZeroDivisionError("Division by zero in Q[i]")
        return Qi(
            (self.re * o.re + self.im * o.im) / denom,
            (self.im * o.re - self.re * o.im) / denom,
        )

    def conj(self) -> Qi:
        return Qi(self.re, -self.im)

    def abs2(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __eq__(self, other: object) -> bool:
        if isinstance(other, Qi):
            return self.re == other.re and self.im == other.im
        if isinstance(other, (int, Fraction)):
            return self.re == Fraction(other) and self.im == 0
        return False

    def to_str(self) -> str:
        if self.im == 0:
            return str(self.re)
        if self.re == 0:
            return f"{self.im}i"
        sign = "+" if self.im > 0 else "-"
        return f"{self.re}{sign}{abs(self.im)}i"

    def __repr__(self) -> str:
        return f"Qi({self.re}, {self.im})"


QiMat = list[list[Qi]]
QMat = list[list[Fraction]]


def qi_eye(n: int) -> QiMat:
    return [[Qi(1) if i == j else Qi(0) for j in range(n)] for i in range(n)]


def qi_mat_add(A: QiMat, B: QiMat) -> QiMat:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def qi_mat_sub(A: QiMat, B: QiMat) -> QiMat:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def qi_mat_scale(c: Qi, A: QiMat) -> QiMat:
    return [[c * x for x in row] for row in A]


def qi_mat_T(A: QiMat) -> QiMat:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def qi_mat_H(A: QiMat) -> QiMat:
    return [[A[i][j].conj() for i in range(len(A))] for j in range(len(A[0]))]


def qi_mat_mul(A: QiMat, B: QiMat) -> QiMat:
    m, k, n = len(A), len(B), len(B[0])
    out = [[Qi(0) for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = Qi(0)
            for t in range(k):
                s = s + A[i][t] * B[t][j]
            out[i][j] = s
    return out


def qi_mat_inv(A: QiMat) -> QiMat:
    n = len(A)
    aug = [list(A[i]) + [Qi(1) if i == j else Qi(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != Qi(0):
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in qi_mat_inv")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != Qi(0):
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def qi_mat_det(A: QiMat) -> Qi:
    n = len(A)
    M = [list(row) for row in A]
    det = Qi(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != Qi(0):
                piv = r
                break
        if piv is None:
            return Qi(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det = det * pv
        for r in range(col + 1, n):
            if M[r][col] != Qi(0):
                f = M[r][col] / pv
                for c in range(col, n):
                    M[r][c] = M[r][c] - f * M[col][c]
    return det


def hermitian_sylvester_minors_qi(H: QiMat) -> list[Fraction]:
    """Verify H == H^H and return exact rational leading principal minors."""
    _require(H == qi_mat_H(H), "Matrix is not Hermitian")
    minors: list[Fraction] = []
    for k in range(1, len(H) + 1):
        sub = [[H[i][j] for j in range(k)] for i in range(k)]
        d = qi_mat_det(sub)
        _require(d.im == 0, "Hermitian principal minor must be real")
        minors.append(d.re)
    return minors


def q_mat_mul(A: QMat, B: QMat) -> QMat:
    m, k, n = len(A), len(B), len(B[0])
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def q_mat_T(A: QMat) -> QMat:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def q_mat_inv(A: QMat) -> QMat:
    n = len(A)
    aug = [list(A[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in q_mat_inv")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def q_mat_det(A: QMat) -> Fraction:
    n = len(A)
    M = [list(row) for row in A]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            if M[r][col] != 0:
                f = M[r][col] / pv
                for c in range(col, n):
                    M[r][c] -= f * M[col][c]
    return det


# ---------------------------------------------------------------------------
# 1. Complex Q[i] Schur-Complement Admittance Elimination
# ---------------------------------------------------------------------------

def schur_eliminate_admittance_qi(Y_full: QiMat, n_ports: int) -> dict[str, object]:
    """Eliminate internal nodes from nodal admittance Y_full over exact Q[i].

    Y_eff = Y_PP - Y_PI Y_II^{-1} Y_IP.
    """
    n = len(Y_full)
    _require(1 <= n_ports < n, "Need 1 <= n_ports < total nodes")
    Y_PP = [[Y_full[i][j] for j in range(n_ports)] for i in range(n_ports)]
    Y_PI = [[Y_full[i][j] for j in range(n_ports, n)] for i in range(n_ports)]
    Y_IP = [[Y_full[i][j] for j in range(n_ports)] for i in range(n_ports, n)]
    Y_II = [[Y_full[i][j] for j in range(n_ports, n)] for i in range(n_ports, n)]

    Y_II_inv = qi_mat_inv(Y_II)
    Y_eff = qi_mat_sub(Y_PP, qi_mat_mul(Y_PI, qi_mat_mul(Y_II_inv, Y_IP)))

    is_reciprocal = (Y_eff == qi_mat_T(Y_eff))
    is_lossless = (qi_mat_add(Y_eff, qi_mat_H(Y_eff)) == [[Qi(0) for _ in range(n_ports)] for _ in range(n_ports)])
    H_re = qi_mat_add(Y_eff, qi_mat_H(Y_eff))
    minors = hermitian_sylvester_minors_qi(H_re)
    return {
        "Y_eff": Y_eff,
        "reciprocal": is_reciprocal,
        "lossless_anti_hermitian": is_lossless,
        "hermitian_part_minors": minors,
        "strictly_passive": all(m > 0 for m in minors),
    }


# ---------------------------------------------------------------------------
# 2. Exact Q[i] Matrix Cayley Scattering Transform
# ---------------------------------------------------------------------------

def cayley_from_admittance_qi(Y: QiMat, z0_sqrt_diag: Sequence[Fraction]) -> dict[str, object]:
    """Compute power-wave scattering S = (I + Y_tilde)^{-1} (I - Y_tilde) over Q[i],
    where Y_tilde = Z0^{1/2} Y Z0^{1/2} with exact rational sqrt port impedances.
    """
    p = len(Y)
    _require(len(z0_sqrt_diag) == p, "Port count mismatch")
    Z0s = [[Qi(z0_sqrt_diag[i]) if i == j else Qi(0) for j in range(p)] for i in range(p)]
    Yt = qi_mat_mul(Z0s, qi_mat_mul(Y, Z0s))
    I = qi_eye(p)
    IpY = qi_mat_add(I, Yt)
    ImY = qi_mat_sub(I, Yt)
    IpY_inv = qi_mat_inv(IpY)
    S = qi_mat_mul(IpY_inv, ImY)

    # Verify exact commutation (I + Yt)^{-1}(I - Yt) == (I - Yt)(I + Yt)^{-1}
    S_right = qi_mat_mul(ImY, IpY_inv)
    _require(S == S_right, "Cayley left/right commutation failed")

    # Exact unitarity defect I - S^H S == 2 (I + Yt^H)^{-1} (Yt + Yt^H) (I + Yt)^{-1}
    SdS = qi_mat_mul(qi_mat_H(S), S)
    defect = qi_mat_sub(I, SdS)
    IpYH_inv = qi_mat_inv(qi_mat_add(I, qi_mat_H(Yt)))
    Yt_herm = qi_mat_add(Yt, qi_mat_H(Yt))
    rhs = qi_mat_scale(Qi(2), qi_mat_mul(IpYH_inv, qi_mat_mul(Yt_herm, IpY_inv)))
    _require(defect == rhs, "Exact Cayley unitarity defect identity failed")

    # Exact inverse Cayley recovery Yt == (I - S)(I + S)^{-1}
    Yt_rec = qi_mat_mul(qi_mat_sub(I, S), qi_mat_inv(qi_mat_add(I, S)))
    _require(Yt_rec == Yt, "Cayley inversion failed")

    defect_minors = hermitian_sylvester_minors_qi(defect)
    return {
        "S": S,
        "Y_tilde": Yt,
        "unitary": (SdS == I),
        "reciprocal": (S == qi_mat_T(S)),
        "defect_identity_exact": True,
        "cayley_inversion_exact": True,
        "defect_sylvester_minors": defect_minors,
        "strict_contraction": all(m > 0 for m in defect_minors),
    }


def cayley_from_impedance_qi(Z: QiMat, z0_sqrt_diag: Sequence[Fraction]) -> dict[str, object]:
    """Compute power-wave scattering S = (Z_tilde - I)(Z_tilde + I)^{-1} over Q[i],
    where Z_tilde = Z0^{-1/2} Z Z0^{-1/2}.
    """
    p = len(Z)
    _require(len(z0_sqrt_diag) == p, "Port count mismatch")
    Z0s_inv = [[Qi(Fraction(1) / z0_sqrt_diag[i]) if i == j else Qi(0) for j in range(p)] for i in range(p)]
    Zt = qi_mat_mul(Z0s_inv, qi_mat_mul(Z, Z0s_inv))
    I = qi_eye(p)
    ZpI = qi_mat_add(Zt, I)
    ZmI = qi_mat_sub(Zt, I)
    ZpI_inv = qi_mat_inv(ZpI)
    S = qi_mat_mul(ZmI, ZpI_inv)
    # Verify exact Cayley recovery Zt == (I + S)(I - S)^{-1}
    Zt_rec = qi_mat_mul(qi_mat_add(I, S), qi_mat_inv(qi_mat_sub(I, S)))
    _require(Zt_rec == Zt, "Impedance Cayley inversion failed")
    return {"S": S, "Z_tilde": Zt, "cayley_inversion_exact": True}


# ---------------------------------------------------------------------------
# 3. Exact Foster Reactance Residue Sum Rule & Slope Monotonicity
# ---------------------------------------------------------------------------

def certify_foster_two_node_qi(
    C_mat: QMat,
    Lstar_mat: QMat,
    w1_sq: Fraction,
    w2_sq: Fraction,
) -> dict[str, object]:
    """Certify exact coupled 2-node Foster residue sum rule sum_k (-2i) Res_{w_k} Z == C^{-1}
    and exact rank-1 outer-product structure det(Res_{w_k} Z) == 0 over Q[i].
    """
    _require(len(C_mat) == 2 and len(Lstar_mat) == 2 and w1_sq != w2_sq, "Need distinct 2-node poles")
    detC = q_mat_det(C_mat)
    _require(detC > 0, "Capacitance matrix must be positive definite")

    def adj_A(w2: Fraction) -> QMat:
        A = [[w2 * C_mat[i][j] - Lstar_mat[i][j] for j in range(2)] for i in range(2)]
        _require(q_mat_det(A) == 0, f"w^2={w2} is not an exact normal-mode pole")
        return [[A[1][1], -A[0][1]], [-A[1][0], A[0][0]]]

    res1_adj = adj_A(w1_sq)
    res2_adj = adj_A(w2_sq)
    Res1 = [[Qi(0, res1_adj[i][j] / (2 * detC * (w1_sq - w2_sq))) for j in range(2)] for i in range(2)]
    Res2 = [[Qi(0, res2_adj[i][j] / (2 * detC * (w2_sq - w1_sq))) for j in range(2)] for i in range(2)]

    # M_k = (-2i) Res_{w_k} Z must be real symmetric, rank-1, and sum to C^{-1}
    M1 = [[(Qi(0, -2) * Res1[i][j]).re for j in range(2)] for i in range(2)]
    M2 = [[(Qi(0, -2) * Res2[i][j]).re for j in range(2)] for i in range(2)]
    rank1_ok = (q_mat_det(M1) == 0 and q_mat_det(M2) == 0)
    sum_M = [[M1[i][j] + M2[i][j] for j in range(2)] for i in range(2)]
    C_inv = q_mat_inv(C_mat)
    sum_rule_exact = (sum_M == C_inv)
    _require(rank1_ok and sum_rule_exact, "Foster rank-1 or sum rule failed")

    # Exact 1-port driving-point Foster reactance slope X'_11(w) > 0 at test probe w = 3
    w_probe = Fraction(3)
    # Z_11(w) = i w (M1_00 / (w^2 - w1_sq) + M2_00 / (w^2 - w2_sq)) -> X_11(w) = w (...)
    # Exact derivative X'_11(w) = sum_k M_k[0][0] * (-(w^2 + w_k^2) / (w^2 - w_k^2)^2) wait:
    # Let's match sign convention Y(w) = -i w C + i L*/w => Z(w) = i w (w^2 C - L*)^-1:
    # For single LC (C, L): Y = -i w C + i/(w L) = -i (w^2 C - 1/L)/w => Z = i w / (w^2 C - 1/L) = -i X(w)
    # where standard Z = +i X(w) uses Y = +i w C + 1/(i w L) => X(w) = w / (1/L - w^2 C), X'(w) = (1/L + w^2 C)/(1/L - w^2 C)^2 > 0!
    slope_pos = (
        M1[0][0] * (w_probe * w_probe + w1_sq) / ((w_probe * w_probe - w1_sq) ** 2)
        + M2[0][0] * (w_probe * w_probe + w2_sq) / ((w_probe * w_probe - w2_sq) ** 2)
    )
    _require(slope_pos > 0, "Foster reactance slope must be strictly positive")

    return {
        "det_C": str(detC),
        "rank1_residues": rank1_ok,
        "sum_rule_exact": sum_rule_exact,
        "C_inv": [[str(x) for x in row] for row in C_inv],
        "M1": [[str(x) for x in row] for row in M1],
        "M2": [[str(x) for x in row] for row in M2],
        "foster_slope_at_w3": str(slope_pos),
    }


# ---------------------------------------------------------------------------
# 4. Exact 0-pi Qubit Mode Decoupling & Fabrication-Tolerance Certifier
# ---------------------------------------------------------------------------

ZERO_PI_M: QMat = [
    [Fraction(1), Fraction(1), Fraction(0)],
    [Fraction(0), Fraction(1), Fraction(1)],
    [Fraction(1), Fraction(0), Fraction(1)],
]


def certify_zero_pi_fabrication_q(
    C: Fraction,
    C_J: Fraction,
    L: Fraction,
    eps_C: Fraction,
    eps_J: Fraction,
    eps_L: Fraction,
    k_max_sq: Fraction | None = None,
) -> dict[str, object]:
    """Certify exact 0-pi qubit decoupling (eps=0) and exact fabrication leakage (eps != 0).

    Coordinate map M with det(M) = 2 maps reduced modes (theta, phi, zeta) to
    grounded 3-node ring fluxes (phi1, phi2, phi3):
      C1 = C(1 + eps_C), C2 = C(1 - eps_C),
      CJ1 = C_J(1 + eps_J), CJ2 = C_J(1 - eps_J),
      L1 = L(1 + eps_L), L2 = L(1 - eps_L).
    """
    _require(C > 0 and C_J > 0 and L > 0, "Circuit parameters must be positive")
    _require(abs(eps_C) < 1 and abs(eps_J) < 1 and abs(eps_L) < 1, "Relative mismatch must be < 1")
    _require(q_mat_det(ZERO_PI_M) == Fraction(2), "det(M) must equal 2")

    C1, C2 = C * (1 + eps_C), C * (1 - eps_C)
    CJ1, CJ2 = C_J * (1 + eps_J), C_J * (1 - eps_J)
    L1, L2 = L * (1 + eps_L), L * (1 - eps_L)

    C_node: QMat = [
        [CJ1 + C2, -C2, Fraction(0)],
        [-C2, C2 + CJ2, -CJ2],
        [Fraction(0), -CJ2, CJ2 + C1],
    ]
    iL1, iL2 = Fraction(1) / L1, Fraction(1) / L2
    Lstar_node: QMat = [
        [iL2, Fraction(0), -iL2],
        [Fraction(0), iL1, Fraction(0)],
        [-iL2, Fraction(0), iL2],
    ]

    Mt = q_mat_T(ZERO_PI_M)
    C_mode = q_mat_mul(Mt, q_mat_mul(C_node, ZERO_PI_M))
    L_mode = q_mat_mul(Mt, q_mat_mul(Lstar_node, ZERO_PI_M))

    # Verify exact off-diagonal laws
    _require(C_mode[0][2] == 2 * C * eps_C, "C_{theta,zeta} != 2*C*eps_C")
    _require(C_mode[0][1] == 2 * C_J * eps_J, "C_{theta,phi} != 2*C_J*eps_J")
    _require(C_mode[1][2] == Fraction(0), "C_{phi,zeta} must stay 0 identically")
    expected_L_pz = -Fraction(2) * eps_L / (L * (1 - eps_L * eps_L))
    _require(L_mode[1][2] == expected_L_pz, "L*_{phi,zeta} closed form mismatch")
    _require(q_mat_det(L_mode) == Fraction(0), "theta zero-mode singularity det(L_mode)==0 failed")

    C_mode_inv = q_mat_inv(C_mode)
    k_tz_sq = (C_mode_inv[0][2] ** 2) / (C_mode_inv[0][0] * C_mode_inv[2][2])

    # When eps_C == eps_J == eps, verify exact closed form k_tz^2 == C * eps^2 / (C + C_J*(1 - eps^2))
    closed_form_match = None
    max_eps_sq_allowed = None
    tolerance_pass = None
    if eps_C == eps_J:
        expected_k_tz_sq = (C * eps_C * eps_C) / (C + C_J * (1 - eps_C * eps_C))
        _require(k_tz_sq == expected_k_tz_sq, "Exact closed-form k_tz^2 failed")
        closed_form_match = True
        if k_max_sq is not None:
            max_eps_sq_allowed = ((C + C_J) * k_max_sq) / (C + C_J * k_max_sq)
            tolerance_pass = (k_tz_sq <= k_max_sq)
            _require(tolerance_pass == (eps_C * eps_C <= max_eps_sq_allowed), "Tolerance inversion equivalence failed")

    return {
        "det_M": "2",
        "C_mode": [[str(x) for x in row] for row in C_mode],
        "L_mode": [[str(x) for x in row] for row in L_mode],
        "C_theta_zeta": str(C_mode[0][2]),
        "C_theta_phi": str(C_mode[0][1]),
        "C_phi_zeta": str(C_mode[1][2]),
        "L_phi_zeta": str(L_mode[1][2]),
        "k_tz_sq": str(k_tz_sq),
        "k_tz_f64": round(math.sqrt(float(k_tz_sq)), 8),
        "closed_form_k_tz_sq_verified": closed_form_match,
        "max_eps_sq_allowed": str(max_eps_sq_allowed) if max_eps_sq_allowed is not None else None,
        "tolerance_pass": tolerance_pass,
    }


# ---------------------------------------------------------------------------
# 5. Exact Caves Amplifier Bound, Friis Cryo-Readout Cascade & SQL Equipartition
# ---------------------------------------------------------------------------

def caves_added_noise_q(gain: Fraction, n_idler: Fraction) -> Fraction:
    _require(gain >= 1 and n_idler >= 0, "Need G >= 1 and n_idler >= 0")
    return (Fraction(1) - Fraction(1) / gain) * (Fraction(1, 2) + n_idler)


def caves_variance_ratio_q(gain: Fraction, n_warm: Fraction, n_vac: Fraction = Fraction(0)) -> Fraction:
    a_warm = caves_added_noise_q(gain, n_warm)
    a_vac = caves_added_noise_q(gain, n_vac)
    return (Fraction(1, 2) + a_warm) / (Fraction(1, 2) + a_vac)


def friis_cascade_q(stages: Sequence[tuple[Fraction, Fraction]], phi_T: Fraction) -> dict[str, object]:
    """Exact Friis input-referred added noise A_tot = sum_j A_j / prod_{k<j} g_k
    and homodyne SNR = 4 * phi_T / (1 + 2 * A_tot).
    """
    _require(len(stages) >= 1 and phi_T > 0, "Need >=1 stage and phi_T > 0")
    cum_gain = Fraction(1)
    a_tot = Fraction(0)
    contributions: list[Fraction] = []
    for g_j, a_j in stages:
        _require(g_j > 0 and a_j >= 0, "Stage gain must be > 0 and added noise >= 0")
        c_j = a_j / cum_gain
        contributions.append(c_j)
        a_tot += c_j
        cum_gain *= g_j
    snr = (Fraction(4) * phi_T) / (Fraction(1) + Fraction(2) * a_tot)
    return {
        "A_tot_exact": str(a_tot),
        "A_tot_f64": round(float(a_tot), 6),
        "SNR_exact": str(snr),
        "SNR_f64": round(float(snr), 6),
        "clears_unit_snr": snr >= 1,
        "stage_contributions_exact": [str(c) for c in contributions],
    }


def sql_excess_ratio_q(k: Fraction) -> Fraction:
    """Exact SQL fractional excess (S_tot(k * Gamma_SQL) - S_SQL) / S_SQL == (k - 1)^2 / (2k)."""
    _require(k > 0, "Detuning ratio k must be > 0")
    return ((k - Fraction(1)) ** 2) / (Fraction(2) * k)


# ---------------------------------------------------------------------------
# Full Certificate Generation & Verification CLI
# ---------------------------------------------------------------------------

def generate_certificate() -> dict[str, object]:
    # 1. Complex Q[i] 3-node (2-port + 1 internal resonator) Schur elimination -> Cayley scattering
    w = Fraction(3)
    C3 = [
        [Fraction(3), Fraction(-1), Fraction(-1)],
        [Fraction(-1), Fraction(4), Fraction(-1)],
        [Fraction(-1), Fraction(-1), Fraction(5)],
    ]
    L3 = [
        [Fraction(6), Fraction(-1), Fraction(-2)],
        [Fraction(-1), Fraction(5), Fraction(-1)],
        [Fraction(-2), Fraction(-1), Fraction(7)],
    ]
    Y3_lossless = [[Qi(0, -w * C3[i][j] + L3[i][j] / w) for j in range(3)] for i in range(3)]
    schur_ll = schur_eliminate_admittance_qi(Y3_lossless, n_ports=2)
    z0_sqrt = [Fraction(5), Fraction(7)]  # Unequal port impedances Z0 = diag(25, 49)
    cayley_ll = cayley_from_admittance_qi(schur_ll["Y_eff"], z0_sqrt)
    cayley_ll_Z = cayley_from_impedance_qi(qi_mat_inv(schur_ll["Y_eff"]), z0_sqrt)
    _require(cayley_ll["S"] == cayley_ll_Z["S"], "Impedance vs admittance Cayley mismatch")

    # Dissipative 3-node RLC Schur -> Cayley strict contraction
    G3 = [
        [Fraction(2, 5), Fraction(-1, 10), Fraction(0)],
        [Fraction(-1, 10), Fraction(3, 5), Fraction(-1, 10)],
        [Fraction(0), Fraction(-1, 10), Fraction(1, 2)],
    ]
    Y3_lossy = [[Y3_lossless[i][j] + Qi(G3[i][j], 0) for j in range(3)] for i in range(3)]
    schur_ls = schur_eliminate_admittance_qi(Y3_lossy, n_ports=2)
    cayley_ls = cayley_from_admittance_qi(schur_ls["Y_eff"], z0_sqrt)
    cayley_ls_Z = cayley_from_impedance_qi(qi_mat_inv(schur_ls["Y_eff"]), z0_sqrt)
    _require(cayley_ls["S"] == cayley_ls_Z["S"], "Lossy impedance vs admittance Cayley mismatch")

    # 2. Direct 2-port canonical lossless & lossy Cayley check (Z0 = diag(25, 49))
    C2_can = [[Fraction(2), Fraction(-1)], [Fraction(-1), Fraction(3)]]
    L2_can = [[Fraction(5), Fraction(-2)], [Fraction(-2), Fraction(4)]]
    G2_can = [[Fraction(2, 5), Fraction(-1, 10)], [Fraction(-1, 10), Fraction(3, 5)]]
    Y2_ll = [[Qi(0, -w * C2_can[i][j] + L2_can[i][j] / w) for j in range(2)] for i in range(2)]
    Y2_ls = [[Y2_ll[i][j] + Qi(G2_can[i][j], 0) for j in range(2)] for i in range(2)]
    can_ll = cayley_from_admittance_qi(Y2_ll, z0_sqrt)
    can_ls = cayley_from_admittance_qi(Y2_ls, z0_sqrt)

    # 3. Exact coupled 2-node Foster residue sum rule (exact rational poles w1=1, w2=2)
    C_fos = [[Fraction(5), Fraction(-3)], [Fraction(-3), Fraction(5)]]
    L_fos = [[Fraction(17), Fraction(-15)], [Fraction(-15), Fraction(17)]]
    foster = certify_foster_two_node_qi(C_fos, L_fos, Fraction(1), Fraction(4))

    # 4. Exact 0-pi qubit decoupling (eps=0) and 1% fabrication asymmetry (eps=1/100)
    zpi_sym = certify_zero_pi_fabrication_q(
        C=Fraction(10), C_J=Fraction(1), L=Fraction(5),
        eps_C=Fraction(0), eps_J=Fraction(0), eps_L=Fraction(0),
        k_max_sq=Fraction(1, 10000),
    )
    zpi_asym = certify_zero_pi_fabrication_q(
        C=Fraction(10), C_J=Fraction(1), L=Fraction(5),
        eps_C=Fraction(1, 100), eps_J=Fraction(1, 100), eps_L=Fraction(1, 100),
        k_max_sq=Fraction(1, 10000),
    )

    # 5. Exact Caves bound (595/199) + 4-stage cryo/HEMT/Room Friis cascade + SQL excess
    caves_var_ratio = caves_variance_ratio_q(Fraction(100), Fraction(2), Fraction(0))
    _require(caves_var_ratio == Fraction(595, 199), "Expected Caves variance ratio 595/199")

    # Canonical 4-stage microwave cryo-readout architectures (exact rational stage parameters):
    # Stage 1: pre-amp / isolator line loss (g1 = 1/2, A1 = 1/2)
    # Stage 2: optional JPA/TWPA cryogenic first-stage amp (cold: g2=10, A2=1/2; bypass: g2=1, A2=0)
    # Stage 3: 4K HEMT (HEMT: g3=100, A3=30; bypass: g3=1, A3=0)
    # Stage 4: Room-temperature LNA (g4=1000, A4=300)
    phi_T = Fraction(38)
    chains = {
        "warm_Room": friis_cascade_q(
            [(Fraction(1, 2), Fraction(1, 2)), (Fraction(1), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(1000), Fraction(334))],
            phi_T,
        ),
        "cold_Room": friis_cascade_q(
            [(Fraction(1, 2), Fraction(1, 2)), (Fraction(1), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(1000), Fraction(326))],
            phi_T,
        ),
        "warm_HEMT": friis_cascade_q(
            [(Fraction(1, 2), Fraction(1, 2)), (Fraction(1), Fraction(0)), (Fraction(100), Fraction(35)), (Fraction(1000), Fraction(334))],
            phi_T,
        ),
        "cold_HEMT": friis_cascade_q(
            [(Fraction(1, 2), Fraction(1, 2)), (Fraction(10), Fraction(1, 2)), (Fraction(100), Fraction(30)), (Fraction(1000), Fraction(300))],
            phi_T,
        ),
    }

    sql_grid = {str(k): str(sql_excess_ratio_q(k)) for k in (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3))}

    payload = {
        "study": "EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1",
        "zero_copy_clean_room": True,
        "schur_3node_to_2port_cayley": {
            "lossless": {
                "Y_eff_reciprocal": schur_ll["reciprocal"],
                "Y_eff_anti_hermitian": schur_ll["lossless_anti_hermitian"],
                "S_unitary": cayley_ll["unitary"],
                "S_reciprocal": cayley_ll["reciprocal"],
                "S_Z_equals_S_Y": True,
                "cayley_inversion_exact": cayley_ll["cayley_inversion_exact"],
            },
            "lossy": {
                "Y_eff_strictly_passive": schur_ls["strictly_passive"],
                "Y_eff_hermitian_minors": [str(m) for m in schur_ls["hermitian_part_minors"]],
                "S_strict_contraction": cayley_ls["strict_contraction"],
                "S_defect_minors": [str(m) for m in cayley_ls["defect_sylvester_minors"]],
                "S_Z_equals_S_Y": True,
            },
        },
        "canonical_2port_cayley_Z0_25_49": {
            "lossless_unitary": can_ll["unitary"],
            "lossless_reciprocal": can_ll["reciprocal"],
            "lossy_defect_minors": [str(m) for m in can_ls["defect_sylvester_minors"]],
            "lossy_strict_contraction": can_ls["strict_contraction"],
        },
        "foster_2node_sum_rule": foster,
        "zero_pi_qubit": {
            "symmetric": zpi_sym,
            "asymmetric_1pct": zpi_asym,
        },
        "caves_friis_sql": {
            "caves_G100_nb2_A_warm": str(caves_added_noise_q(Fraction(100), Fraction(2))),
            "caves_G100_nb0_A_vac": str(caves_added_noise_q(Fraction(100), Fraction(0))),
            "caves_variance_ratio_exact": str(caves_var_ratio),
            "friis_4stage_chains": chains,
            "sql_excess_ratios": sql_grid,
        },
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload["payload_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return payload


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exact Q[i] Cayley-Schur & 0-pi Qubit Certifier")
    parser.add_argument("--write", type=Path, default=None, help="Write certificate JSON to path")
    parser.add_argument("--check", type=Path, default=None, help="Verify bit-identical parity against certificate JSON")
    parser.add_argument("--json", action="store_true", help="Print certificate JSON to stdout")
    args = parser.parse_args(argv)

    cert = generate_certificate()
    rendered = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    if args.write is not None:
        args.write.write_text(rendered, encoding="utf-8")
    if args.check is not None:
        existing = args.check.read_text(encoding="utf-8")
        if existing != rendered:
            raise SystemExit(f"CERTIFICATE_MISMATCH: {args.check}")
    if args.json or (args.write is None and args.check is None):
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
