#!/usr/bin/env python3
"""Exact rational verifier and certificate generator for athermal tolerance stackups.

Checks five theorem families over exact integer nanometers and independent
SI-unit fractions.Fraction arithmetic:
  1. Exact worst-case interval enclosure and explicit corner witnesses.
  2. Exact athermalization hyperplane (S_th = 0) on a three-material optical bench.
  3. Exact Cauchy-Schwarz bounds and correlated-thermal RSS under-certification.
  4. Exact CNC corner-fillet / slot clearance and serial Minkowski additivity/cancellation.
  5. Exact fixed-point scaling invariance and IEEE-754 binary64 boundary sign flip.

Read-only by default; pass --write <path> to regenerate certificate.json.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import pathlib
import sys
from fractions import Fraction
from typing import Any

SCHEMA_VERSION = "1.0.0"
POW2_55 = 1 << 55


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def is_exact_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def require_int(mapping: dict[str, Any], key: str) -> int:
    require(key in mapping, f"missing integer key: {key}")
    val = mapping[key]
    require(is_exact_int(val), f"key {key} must be an exact integer")
    return val


def require_keys_exact(mapping: dict[str, Any], expected: set[str], context: str) -> None:
    require(isinstance(mapping, dict), f"{context} must be an object")
    actual = set(mapping.keys())
    if actual != expected:
        missing = sorted(expected - actual)
        extra = sorted(actual - expected)
        raise ValueError(f"{context} keys mismatch (missing={missing}, extra={extra})")


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def parse_components(raw: Any, context: str) -> list[dict[str, int]]:
    require(isinstance(raw, list) and len(raw) > 0, f"{context} must be a non-empty list")
    comps: list[dict[str, int]] = []
    for idx, item in enumerate(raw):
        require_keys_exact(item, {"sign", "len", "alpha", "half_tol"}, f"{context}[{idx}]")
        sign = require_int(item, "sign")
        length = require_int(item, "len")
        alpha = require_int(item, "alpha")
        half_tol = require_int(item, "half_tol")
        require(sign in (-1, 1), f"{context}[{idx}].sign must be -1 or +1")
        require(length > 0, f"{context}[{idx}].len must be positive")
        require(alpha >= 0, f"{context}[{idx}].alpha must be non-negative")
        require(half_tol >= 0, f"{context}[{idx}].half_tol must be non-negative")
        comps.append({"sign": sign, "len": length, "alpha": alpha, "half_tol": half_tol})
    return comps


def sth_int(cs: list[dict[str, int]]) -> int:
    return sum(c["sign"] * c["len"] * c["alpha"] for c in cs)


def pos_thermal_sum_int(cs: list[dict[str, int]]) -> int:
    return sum(c["len"] * c["alpha"] for c in cs if c["sign"] == 1)


def neg_thermal_sum_int(cs: list[dict[str, int]]) -> int:
    return sum(c["len"] * c["alpha"] for c in cs if c["sign"] == -1)


def tol_half_width_int(cs: list[dict[str, int]]) -> int:
    return sum(c["half_tol"] for c in cs)


def min_thermal_int(s_th: int, dT_min: int, dT_max: int) -> int:
    return s_th * dT_min if s_th >= 0 else s_th * dT_max


def max_thermal_int(s_th: int, dT_min: int, dT_max: int) -> int:
    return s_th * dT_max if s_th >= 0 else s_th * dT_min


def worst_case_min_int(c0: int, cs: list[dict[str, int]], dT_min: int, dT_max: int) -> int:
    return c0 + min_thermal_int(sth_int(cs), dT_min, dT_max) - tol_half_width_int(cs)


def worst_case_max_int(c0: int, cs: list[dict[str, int]], dT_min: int, dT_max: int) -> int:
    return c0 + max_thermal_int(sth_int(cs), dT_min, dT_max) + tol_half_width_int(cs)


def clearance_int(c0: int, cs: list[dict[str, int]], dT: int, deltas: list[int]) -> int:
    require(len(deltas) == len(cs), "deltas length mismatch")
    dev = sum(c["sign"] * d for c, d in zip(cs, deltas))
    return c0 + sth_int(cs) * dT + dev


def min_corner_dT_int(cs: list[dict[str, int]], dT_min: int, dT_max: int) -> int:
    return dT_min if sth_int(cs) >= 0 else dT_max


def max_corner_dT_int(cs: list[dict[str, int]], dT_min: int, dT_max: int) -> int:
    return dT_max if sth_int(cs) >= 0 else dT_min


def min_corner_deltas_int(cs: list[dict[str, int]]) -> list[int]:
    return [-c["sign"] * c["half_tol"] for c in cs]


def max_corner_deltas_int(cs: list[dict[str, int]]) -> list[int]:
    return [c["sign"] * c["half_tol"] for c in cs]


def within_tol_int(cs: list[dict[str, int]], deltas: list[int]) -> bool:
    if len(deltas) != len(cs):
        return False
    return all(-c["half_tol"] <= d <= c["half_tol"] for c, d in zip(cs, deltas))


def l2_norm_sq_int(xs: list[int]) -> int:
    return sum(x * x for x in xs)


def thermal_shifts_int(cs: list[dict[str, int]], dT: int) -> list[int]:
    return [c["sign"] * c["len"] * c["alpha"] * dT for c in cs]


def scale_components(k: int, cs: list[dict[str, int]]) -> list[dict[str, int]]:
    return [
        {
            "sign": c["sign"],
            "len": k * c["len"],
            "alpha": c["alpha"],
            "half_tol": k * c["half_tol"],
        }
        for c in cs
    ]


def eff_radius_int(r_tool: int, e_runout: int, e_defl: int, r_tool_alpha: int, dT: int) -> int:
    return r_tool + e_runout + e_defl + r_tool_alpha * dT


def clearance_si_fraction(c0_nm: int, cs: list[dict[str, int]], dT_k: int, deltas_nm: list[int]) -> Fraction:
    """Independent SI-unit oracle (meters, K, dimensionless CTE) over Q."""
    c0_m = Fraction(c0_nm, 10**9)
    s_th_m_per_k = sum(
        (
            Fraction(c["sign"]) * Fraction(c["len"], 100) * Fraction(c["alpha"], 10**7)
            for c in cs
        ),
        Fraction(0),
    )
    dev_m = sum(
        (Fraction(c["sign"]) * Fraction(d, 10**9) for c, d in zip(cs, deltas_nm)),
        Fraction(0),
    )
    return c0_m + s_th_m_per_k * Fraction(dT_k) + dev_m


def verify_exhaustive_box_corners(
    c0: int,
    cs: list[dict[str, int]],
    dT_min: int,
    dT_max: int,
    expected_min: int,
    expected_max: int,
    label: str,
) -> None:
    """Independently enumerate all 2^(n+1) vertices of [dT_min, dT_max] x prod[-t_i, t_i]."""
    require(dT_min <= dT_max, f"{label}: dT_min > dT_max")
    dT_choices = [dT_min, dT_max]
    delta_choices = [(-c["half_tol"], c["half_tol"]) for c in cs]
    min_seen: int | None = None
    max_seen: int | None = None
    for dT in dT_choices:
        for deltas_tuple in itertools.product(*delta_choices):
            deltas = list(deltas_tuple)
            val = clearance_int(c0, cs, dT, deltas)
            val_q = clearance_si_fraction(c0, cs, dT, deltas)
            require(val_q == Fraction(val, 10**9), f"{label}: SI Fraction mismatch at corner")
            if min_seen is None or val < min_seen:
                min_seen = val
            if max_seen is None or val > max_seen:
                max_seen = val
    require(min_seen == expected_min, f"{label}: exhaustive min {min_seen} != {expected_min}")
    require(max_seen == expected_max, f"{label}: exhaustive max {max_seen} != {expected_max}")


def build_canonical_certificate() -> dict[str, Any]:
    optical_cs = [
        {"sign": 1, "len": 10, "alpha": 236, "half_tol": 1200},
        {"sign": -1, "len": 50, "alpha": 12, "half_tol": 1500},
        {"sign": -1, "len": 20, "alpha": 88, "half_tol": 1300},
    ]
    opt_c0, opt_dT_min, opt_dT_max = 10000, -60, 65
    opt_min = worst_case_min_int(opt_c0, optical_cs, opt_dT_min, opt_dT_max)
    opt_max = worst_case_max_int(opt_c0, optical_cs, opt_dT_min, opt_dT_max)

    spindle_cs = [
        {"sign": -1, "len": 5, "alpha": 120, "half_tol": 1500},
        {"sign": -1, "len": 3, "alpha": 236, "half_tol": 2000},
        {"sign": -1, "len": 2, "alpha": 190, "half_tol": 1000},
        {"sign": 1, "len": 4, "alpha": 120, "half_tol": 1200},
        {"sign": -1, "len": 1, "alpha": 236, "half_tol": 800},
    ]
    sp_c0, sp_dT_min, sp_dT_max, sp_dT_eval = 62000, -10, 40, 40
    sp_sth = sth_int(spindle_cs)
    sp_tol_w = tol_half_width_int(spindle_cs)
    sp_tol_l2 = l2_norm_sq_int([c["half_tol"] for c in spindle_cs])
    sp_th_l2 = l2_norm_sq_int(thermal_shifts_int(spindle_cs, sp_dT_eval))
    sp_rss_sq = sp_tol_l2 + sp_th_l2
    sp_hybrid_nom = sp_c0 + sp_sth * sp_dT_eval
    sp_witness = min_corner_deltas_int(spindle_cs)
    sp_wc_loss = sp_tol_w - sp_sth * sp_dT_eval
    sp_wc_eval = clearance_int(sp_c0, spindle_cs, sp_dT_eval, sp_witness)

    bracket_cs = [{"sign": 1, "len": 8, "alpha": 236, "half_tol": 1000}]
    rib_cs = [{"sign": 1, "len": 4, "alpha": 236, "half_tol": 800}]
    strut_cs = [{"sign": -1, "len": 15, "alpha": 120, "half_tol": 1500}]
    ser_dT_min, ser_dT_max = -30, 70
    br_c0, rib_c0, st_c0 = 8000, 5000, 6000

    same_coupled_min = worst_case_min_int(br_c0 + rib_c0, bracket_cs + rib_cs, ser_dT_min, ser_dT_max)
    same_decoupled_min = worst_case_min_int(br_c0, bracket_cs, ser_dT_min, ser_dT_max) + worst_case_min_int(
        rib_c0, rib_cs, ser_dT_min, ser_dT_max
    )
    same_coupled_max = worst_case_max_int(br_c0 + rib_c0, bracket_cs + rib_cs, ser_dT_min, ser_dT_max)
    same_decoupled_max = worst_case_max_int(br_c0, bracket_cs, ser_dT_min, ser_dT_max) + worst_case_max_int(
        rib_c0, rib_cs, ser_dT_min, ser_dT_max
    )
    opp_coupled_min = worst_case_min_int(br_c0 + st_c0, bracket_cs + strut_cs, ser_dT_min, ser_dT_max)
    opp_decoupled_min = worst_case_min_int(br_c0, bracket_cs, ser_dT_min, ser_dT_max) + worst_case_min_int(
        st_c0, strut_cs, ser_dT_min, ser_dT_max
    )
    opp_coupled_max = worst_case_max_int(br_c0 + st_c0, bracket_cs + strut_cs, ser_dT_min, ser_dT_max)
    opp_decoupled_max = worst_case_max_int(br_c0, bracket_cs, ser_dT_min, ser_dT_max) + worst_case_max_int(
        st_c0, strut_cs, ser_dT_min, ser_dT_max
    )

    pass_eff = eff_radius_int(3000000, 2000, 3000, 18, 30)
    over_eff = eff_radius_int(3000000, 2000, 3000, 18, 120)

    payload: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "unit_convention": {
            "cte": "0.1_ppm_per_K",
            "length": "cm",
            "sensitivity": "nm_per_K",
            "temperature": "K",
            "tolerance_and_clearance": "nm",
        },
        "scenarios": {
            "optical_bench_athermal": {
                "c0": opt_c0,
                "components": optical_cs,
                "dT_max": opt_dT_max,
                "dT_min": opt_dT_min,
                "expected": {
                    "S_th": sth_int(optical_cs),
                    "box_width": opt_max - opt_min,
                    "max_corner_dT": max_corner_dT_int(optical_cs, opt_dT_min, opt_dT_max),
                    "max_corner_deltas": max_corner_deltas_int(optical_cs),
                    "min_corner_dT": min_corner_dT_int(optical_cs, opt_dT_min, opt_dT_max),
                    "min_corner_deltas": min_corner_deltas_int(optical_cs),
                    "neg_thermal_sum": neg_thermal_sum_int(optical_cs),
                    "pos_thermal_sum": pos_thermal_sum_int(optical_cs),
                    "tol_half_width": tol_half_width_int(optical_cs),
                    "worst_case_max": opt_max,
                    "worst_case_min": opt_min,
                },
            },
            "spindle_rss_failure": {
                "c0": sp_c0,
                "components": spindle_cs,
                "dT_eval": sp_dT_eval,
                "dT_max": sp_dT_max,
                "dT_min": sp_dT_min,
                "expected": {
                    "S_th": sp_sth,
                    "c0_sq": sp_c0 * sp_c0,
                    "cauchy_schwarz_lhs": sp_tol_w * sp_tol_w,
                    "cauchy_schwarz_rhs": len(spindle_cs) * sp_tol_l2,
                    "hybrid_nominal_clearance": sp_hybrid_nom,
                    "hybrid_nominal_sq": sp_hybrid_nom * sp_hybrid_nom,
                    "rss_margin_sq": sp_rss_sq,
                    "thermal_l2_sq": sp_th_l2,
                    "thermal_shift_eval": sp_sth * sp_dT_eval,
                    "tol_half_width": sp_tol_w,
                    "tol_l2_sq": sp_tol_l2,
                    "worst_case_loss": sp_wc_loss,
                    "worst_case_max_box": worst_case_max_int(sp_c0, spindle_cs, sp_dT_min, sp_dT_max),
                    "worst_case_min_at_eval": sp_wc_eval,
                    "worst_case_min_box": worst_case_min_int(sp_c0, spindle_cs, sp_dT_min, sp_dT_max),
                },
                "witness_deltas": sp_witness,
            },
            "serial_minkowski": {
                "bracket": {"c0": br_c0, "components": bracket_cs},
                "dT_max": ser_dT_max,
                "dT_min": ser_dT_min,
                "expected": {
                    "opposing_coupled_max": opp_coupled_max,
                    "opposing_coupled_min": opp_coupled_min,
                    "opposing_decoupled_max": opp_decoupled_max,
                    "opposing_decoupled_min": opp_decoupled_min,
                    "opposing_tightening_gain": opp_coupled_min - opp_decoupled_min,
                    "same_sign_coupled_max": same_coupled_max,
                    "same_sign_coupled_min": same_coupled_min,
                    "same_sign_decoupled_max": same_decoupled_max,
                    "same_sign_decoupled_min": same_decoupled_min,
                },
                "rib": {"c0": rib_c0, "components": rib_cs},
                "strut": {"c0": st_c0, "components": strut_cs},
            },
            "cnc_fillet": {
                "overcut_case": {
                    "dT_max": 120,
                    "dT_min": -10,
                    "e_defl": 3000,
                    "e_runout": 2000,
                    "expected_eff_radius_max": over_eff,
                    "expected_overcut_depth": over_eff - 3005000,
                    "r_fillet": 3005000,
                    "r_tool": 3000000,
                    "r_tool_alpha": 18,
                },
                "pass_case": {
                    "dT_max": 30,
                    "dT_min": -10,
                    "e_defl": 3000,
                    "e_runout": 2000,
                    "expected_eff_radius_max": pass_eff,
                    "expected_fillet_margin": 3010000 - pass_eff,
                    "expected_slot_margin": 6012000 - 2 * pass_eff,
                    "r_fillet": 3010000,
                    "r_tool": 3000000,
                    "r_tool_alpha": 18,
                    "slot_width": 6012000,
                },
            },
            "fixed_point_scaling": {
                "binary64_boundary": {
                    "denom_exp": 55,
                    "exact_num_over_10_pow2_55": -10,
                    "fl_01_num": 3602879701896397,
                    "fl_01_plus_02_num": 10808639105689192,
                    "fl_02_num": 7205759403792794,
                    "fl_03_num": 10808639105689190,
                    "float_num_over_pow2_55": 1,
                },
                "scale_factors": [1, 1000, 1000000],
            },
        },
    }

    digest = sha256_hex(canonical_json_bytes(payload))
    return {"payload": payload, "payload_sha256": digest}


def verify_certificate_dict(doc: dict[str, Any]) -> dict[str, str]:
    require_keys_exact(doc, {"payload", "payload_sha256"}, "root")
    payload = doc["payload"]
    digest = doc["payload_sha256"]
    require(isinstance(digest, str) and len(digest) == 64, "payload_sha256 must be 64-char hex")
    computed_digest = sha256_hex(canonical_json_bytes(payload))
    require(digest == computed_digest, f"payload_sha256 mismatch: expected {computed_digest}, got {digest}")

    require_keys_exact(payload, {"schema_version", "unit_convention", "scenarios"}, "payload")
    require(payload["schema_version"] == SCHEMA_VERSION, "unsupported schema_version")
    require_keys_exact(
        payload["unit_convention"],
        {"cte", "length", "sensitivity", "temperature", "tolerance_and_clearance"},
        "unit_convention",
    )
    require(payload["unit_convention"]["length"] == "cm", "unit_convention.length mismatch")
    require(payload["unit_convention"]["cte"] == "0.1_ppm_per_K", "unit_convention.cte mismatch")
    require(payload["unit_convention"]["sensitivity"] == "nm_per_K", "unit_convention.sensitivity mismatch")
    require(payload["unit_convention"]["temperature"] == "K", "unit_convention.temperature mismatch")
    require(
        payload["unit_convention"]["tolerance_and_clearance"] == "nm",
        "unit_convention.tolerance_and_clearance mismatch",
    )

    scenarios = payload["scenarios"]
    require_keys_exact(
        scenarios,
        {
            "optical_bench_athermal",
            "spindle_rss_failure",
            "serial_minkowski",
            "cnc_fillet",
            "fixed_point_scaling",
        },
        "scenarios",
    )

    # 1. Optical bench athermalization & exact box enclosure
    opt = scenarios["optical_bench_athermal"]
    require_keys_exact(opt, {"c0", "components", "dT_min", "dT_max", "expected"}, "optical_bench_athermal")
    opt_c0 = require_int(opt, "c0")
    opt_dT_min = require_int(opt, "dT_min")
    opt_dT_max = require_int(opt, "dT_max")
    require(opt_dT_min < opt_dT_max, "optical_bench_athermal requires dT_min < dT_max")
    opt_cs = parse_components(opt["components"], "optical_bench_athermal.components")
    opt_exp = opt["expected"]
    require_keys_exact(
        opt_exp,
        {
            "S_th",
            "pos_thermal_sum",
            "neg_thermal_sum",
            "tol_half_width",
            "worst_case_min",
            "worst_case_max",
            "box_width",
            "min_corner_dT",
            "min_corner_deltas",
            "max_corner_dT",
            "max_corner_deltas",
        },
        "optical_bench_athermal.expected",
    )
    opt_sth = sth_int(opt_cs)
    opt_pos = pos_thermal_sum_int(opt_cs)
    opt_neg = neg_thermal_sum_int(opt_cs)
    opt_tol = tol_half_width_int(opt_cs)
    opt_min = worst_case_min_int(opt_c0, opt_cs, opt_dT_min, opt_dT_max)
    opt_max = worst_case_max_int(opt_c0, opt_cs, opt_dT_min, opt_dT_max)
    require(opt_sth == 0, "optical_bench_athermal must satisfy S_th == 0")
    require(opt_pos == opt_neg and opt_pos > 0, "optical_bench_athermal positive/negative thermal balance failed")
    require(require_int(opt_exp, "S_th") == opt_sth, "optical S_th mismatch")
    require(require_int(opt_exp, "pos_thermal_sum") == opt_pos, "optical pos_thermal_sum mismatch")
    require(require_int(opt_exp, "neg_thermal_sum") == opt_neg, "optical neg_thermal_sum mismatch")
    require(require_int(opt_exp, "tol_half_width") == opt_tol, "optical tol_half_width mismatch")
    require(require_int(opt_exp, "worst_case_min") == opt_min, "optical worst_case_min mismatch")
    require(require_int(opt_exp, "worst_case_max") == opt_max, "optical worst_case_max mismatch")
    require(opt_min == opt_c0 - opt_tol and opt_max == opt_c0 + opt_tol, "athermal width collapse failed")
    require(opt_min > 0, "optical bench must maintain positive worst-case clearance")
    require(
        require_int(opt_exp, "box_width") == opt_max - opt_min == abs(opt_sth) * (opt_dT_max - opt_dT_min) + 2 * opt_tol,
        "optical box_width identity failed",
    )
    min_dT_opt = require_int(opt_exp, "min_corner_dT")
    max_dT_opt = require_int(opt_exp, "max_corner_dT")
    min_deltas_opt = opt_exp["min_corner_deltas"]
    max_deltas_opt = opt_exp["max_corner_deltas"]
    require(
        isinstance(min_deltas_opt, list) and all(is_exact_int(x) for x in min_deltas_opt),
        "optical min_corner_deltas invalid",
    )
    require(
        isinstance(max_deltas_opt, list) and all(is_exact_int(x) for x in max_deltas_opt),
        "optical max_corner_deltas invalid",
    )
    require(opt_dT_min <= min_dT_opt <= opt_dT_max, "optical min_corner_dT out of range")
    require(opt_dT_min <= max_dT_opt <= opt_dT_max, "optical max_corner_dT out of range")
    require(within_tol_int(opt_cs, min_deltas_opt), "optical min_corner_deltas outside tolerance box")
    require(within_tol_int(opt_cs, max_deltas_opt), "optical max_corner_deltas outside tolerance box")
    require(clearance_int(opt_c0, opt_cs, min_dT_opt, min_deltas_opt) == opt_min, "optical min witness mismatch")
    require(clearance_int(opt_c0, opt_cs, max_dT_opt, max_deltas_opt) == opt_max, "optical max witness mismatch")
    # Temperature invariance across extreme excursions
    for probe_dT in (-500, opt_dT_min, 0, opt_dT_max, 500):
        require(
            clearance_int(opt_c0, opt_cs, probe_dT, min_deltas_opt) == opt_min,
            f"optical athermal invariance failed at dT={probe_dT}",
        )
    verify_exhaustive_box_corners(opt_c0, opt_cs, opt_dT_min, opt_dT_max, opt_min, opt_max, "optical_bench")

    # 2. Spindle RSS under-certification & Cauchy-Schwarz bounds
    sp = scenarios["spindle_rss_failure"]
    require_keys_exact(
        sp,
        {"c0", "components", "dT_min", "dT_max", "dT_eval", "witness_deltas", "expected"},
        "spindle_rss_failure",
    )
    sp_c0 = require_int(sp, "c0")
    sp_dT_min = require_int(sp, "dT_min")
    sp_dT_max = require_int(sp, "dT_max")
    sp_dT_eval = require_int(sp, "dT_eval")
    require(sp_c0 > 0, "spindle c0 must be positive")
    require(sp_dT_min <= sp_dT_eval <= sp_dT_max, "spindle dT_eval outside temperature range")
    sp_cs = parse_components(sp["components"], "spindle_rss_failure.components")
    sp_witness = sp["witness_deltas"]
    require(isinstance(sp_witness, list) and all(is_exact_int(x) for x in sp_witness), "spindle witness_deltas invalid")
    require(within_tol_int(sp_cs, sp_witness), "spindle witness_deltas outside tolerance box")
    sp_exp = sp["expected"]
    require_keys_exact(
        sp_exp,
        {
            "S_th",
            "thermal_shift_eval",
            "tol_half_width",
            "tol_l2_sq",
            "thermal_l2_sq",
            "rss_margin_sq",
            "c0_sq",
            "hybrid_nominal_clearance",
            "hybrid_nominal_sq",
            "worst_case_loss",
            "worst_case_min_at_eval",
            "worst_case_min_box",
            "worst_case_max_box",
            "cauchy_schwarz_lhs",
            "cauchy_schwarz_rhs",
        },
        "spindle_rss_failure.expected",
    )
    sp_sth = sth_int(sp_cs)
    sp_shift = sp_sth * sp_dT_eval
    sp_tol_w = tol_half_width_int(sp_cs)
    sp_tols = [c["half_tol"] for c in sp_cs]
    sp_tol_l2 = l2_norm_sq_int(sp_tols)
    sp_th_shifts = thermal_shifts_int(sp_cs, sp_dT_eval)
    sp_th_l2 = l2_norm_sq_int(sp_th_shifts)
    sp_rss_sq = sp_tol_l2 + sp_th_l2
    sp_c0_sq = sp_c0 * sp_c0
    sp_hybrid_nom = sp_c0 + sp_shift
    sp_hybrid_sq = sp_hybrid_nom * sp_hybrid_nom
    sp_wc_loss = sp_tol_w - sp_shift
    sp_witness_val = clearance_int(sp_c0, sp_cs, sp_dT_eval, sp_witness)
    sp_wc_min_box = worst_case_min_int(sp_c0, sp_cs, sp_dT_min, sp_dT_max)
    sp_wc_max_box = worst_case_max_int(sp_c0, sp_cs, sp_dT_min, sp_dT_max)
    cs_lhs = sp_tol_w * sp_tol_w
    cs_rhs = len(sp_cs) * sp_tol_l2

    require(require_int(sp_exp, "S_th") == sp_sth, "spindle S_th mismatch")
    require(require_int(sp_exp, "thermal_shift_eval") == sp_shift, "spindle thermal_shift_eval mismatch")
    require(require_int(sp_exp, "tol_half_width") == sp_tol_w, "spindle tol_half_width mismatch")
    require(require_int(sp_exp, "tol_l2_sq") == sp_tol_l2, "spindle tol_l2_sq mismatch")
    require(require_int(sp_exp, "thermal_l2_sq") == sp_th_l2, "spindle thermal_l2_sq mismatch")
    require(require_int(sp_exp, "rss_margin_sq") == sp_rss_sq, "spindle rss_margin_sq mismatch")
    require(require_int(sp_exp, "c0_sq") == sp_c0_sq, "spindle c0_sq mismatch")
    require(
        require_int(sp_exp, "hybrid_nominal_clearance") == sp_hybrid_nom,
        "spindle hybrid_nominal_clearance mismatch",
    )
    require(require_int(sp_exp, "hybrid_nominal_sq") == sp_hybrid_sq, "spindle hybrid_nominal_sq mismatch")
    require(require_int(sp_exp, "worst_case_loss") == sp_wc_loss, "spindle worst_case_loss mismatch")
    require(
        require_int(sp_exp, "worst_case_min_at_eval") == sp_witness_val,
        "spindle worst_case_min_at_eval mismatch",
    )
    require(require_int(sp_exp, "worst_case_min_box") == sp_wc_min_box, "spindle worst_case_min_box mismatch")
    require(require_int(sp_exp, "worst_case_max_box") == sp_wc_max_box, "spindle worst_case_max_box mismatch")
    require(require_int(sp_exp, "cauchy_schwarz_lhs") == cs_lhs, "spindle cauchy_schwarz_lhs mismatch")
    require(require_int(sp_exp, "cauchy_schwarz_rhs") == cs_rhs, "spindle cauchy_schwarz_rhs mismatch")

    # Core mathematical predicates for RSS failure & Cauchy-Schwarz
    require(sp_tol_l2 <= cs_lhs <= cs_rhs, "spindle Cauchy-Schwarz chain failed")
    require(sp_tol_l2 < cs_lhs, "spindle strict L2 < L1 gap failed")
    require(sum(sp_th_shifts) == sp_shift, "spindle thermal shifts sum != S_th * dT")
    require(sp_rss_sq < sp_c0_sq, "spindle full uncorrelated RSS must falsely certify pass")
    require(sp_hybrid_nom > 0 and sp_tol_l2 < sp_hybrid_sq, "spindle hybrid RSS must falsely certify pass")
    require(sp_c0 < sp_wc_loss, "spindle worst_case_loss must exceed c0")
    require(sp_witness_val == sp_c0 - sp_wc_loss and sp_witness_val < 0, "spindle witness must strictly bind (< 0)")
    require(
        clearance_si_fraction(sp_c0, sp_cs, sp_dT_eval, sp_witness) == Fraction(sp_witness_val, 10**9),
        "spindle SI Fraction witness mismatch",
    )
    verify_exhaustive_box_corners(sp_c0, sp_cs, sp_dT_min, sp_dT_max, sp_wc_min_box, sp_wc_max_box, "spindle")

    # Uniform Cauchy-Schwarz sharpness across n = 1..8
    for n in range(1, 9):
        t_val = 750
        u_l1 = n * t_val
        u_l2_sq = n * t_val * t_val
        require(u_l1 * u_l1 == n * u_l2_sq, f"uniform Cauchy-Schwarz equality failed at n={n}")
        if n >= 2:
            require(u_l2_sq < u_l1 * u_l1, f"uniform strict L2 < L1 failed at n={n}")

    # 3. Serial Minkowski additivity (same sign) & strict tightening (opposing sign)
    ser = scenarios["serial_minkowski"]
    require_keys_exact(ser, {"dT_min", "dT_max", "bracket", "rib", "strut", "expected"}, "serial_minkowski")
    ser_dT_min = require_int(ser, "dT_min")
    ser_dT_max = require_int(ser, "dT_max")
    require(ser_dT_min < ser_dT_max, "serial_minkowski requires dT_min < dT_max")

    def parse_sub(name: str) -> tuple[int, list[dict[str, int]]]:
        sub = ser[name]
        require_keys_exact(sub, {"c0", "components"}, f"serial_minkowski.{name}")
        return require_int(sub, "c0"), parse_components(sub["components"], f"serial_minkowski.{name}.components")

    br_c0, br_cs = parse_sub("bracket")
    rib_c0, rib_cs = parse_sub("rib")
    st_c0, st_cs = parse_sub("strut")
    require(sth_int(br_cs) * sth_int(rib_cs) >= 0, "bracket and rib must have same-sign S_th")
    require(sth_int(br_cs) * sth_int(st_cs) < 0, "bracket and strut must have opposing-sign S_th")

    same_c_min = worst_case_min_int(br_c0 + rib_c0, br_cs + rib_cs, ser_dT_min, ser_dT_max)
    same_d_min = worst_case_min_int(br_c0, br_cs, ser_dT_min, ser_dT_max) + worst_case_min_int(
        rib_c0, rib_cs, ser_dT_min, ser_dT_max
    )
    same_c_max = worst_case_max_int(br_c0 + rib_c0, br_cs + rib_cs, ser_dT_min, ser_dT_max)
    same_d_max = worst_case_max_int(br_c0, br_cs, ser_dT_min, ser_dT_max) + worst_case_max_int(
        rib_c0, rib_cs, ser_dT_min, ser_dT_max
    )
    opp_c_min = worst_case_min_int(br_c0 + st_c0, br_cs + st_cs, ser_dT_min, ser_dT_max)
    opp_d_min = worst_case_min_int(br_c0, br_cs, ser_dT_min, ser_dT_max) + worst_case_min_int(
        st_c0, st_cs, ser_dT_min, ser_dT_max
    )
    opp_c_max = worst_case_max_int(br_c0 + st_c0, br_cs + st_cs, ser_dT_min, ser_dT_max)
    opp_d_max = worst_case_max_int(br_c0, br_cs, ser_dT_min, ser_dT_max) + worst_case_max_int(
        st_c0, st_cs, ser_dT_min, ser_dT_max
    )

    ser_exp = ser["expected"]
    require_keys_exact(
        ser_exp,
        {
            "same_sign_coupled_min",
            "same_sign_decoupled_min",
            "same_sign_coupled_max",
            "same_sign_decoupled_max",
            "opposing_coupled_min",
            "opposing_decoupled_min",
            "opposing_coupled_max",
            "opposing_decoupled_max",
            "opposing_tightening_gain",
        },
        "serial_minkowski.expected",
    )
    require(same_c_min == same_d_min, "same-sign Minkowski min equality failed")
    require(same_c_max == same_d_max, "same-sign Minkowski max equality failed")
    require(opp_d_min < opp_c_min and opp_d_min < 0 < opp_c_min, "opposing-sign min cancellation failed")
    require(opp_c_max < opp_d_max, "opposing-sign max cancellation failed")
    require(require_int(ser_exp, "same_sign_coupled_min") == same_c_min, "same_sign_coupled_min mismatch")
    require(require_int(ser_exp, "same_sign_decoupled_min") == same_d_min, "same_sign_decoupled_min mismatch")
    require(require_int(ser_exp, "same_sign_coupled_max") == same_c_max, "same_sign_coupled_max mismatch")
    require(require_int(ser_exp, "same_sign_decoupled_max") == same_d_max, "same_sign_decoupled_max mismatch")
    require(require_int(ser_exp, "opposing_coupled_min") == opp_c_min, "opposing_coupled_min mismatch")
    require(require_int(ser_exp, "opposing_decoupled_min") == opp_d_min, "opposing_decoupled_min mismatch")
    require(require_int(ser_exp, "opposing_coupled_max") == opp_c_max, "opposing_coupled_max mismatch")
    require(require_int(ser_exp, "opposing_decoupled_max") == opp_d_max, "opposing_decoupled_max mismatch")
    require(
        require_int(ser_exp, "opposing_tightening_gain") == opp_c_min - opp_d_min,
        "opposing_tightening_gain mismatch",
    )
    verify_exhaustive_box_corners(
        br_c0 + rib_c0, br_cs + rib_cs, ser_dT_min, ser_dT_max, same_c_min, same_c_max, "serial_same_sign"
    )
    verify_exhaustive_box_corners(
        br_c0 + st_c0, br_cs + st_cs, ser_dT_min, ser_dT_max, opp_c_min, opp_c_max, "serial_opposing"
    )

    # 4. CNC corner-fillet & slot clearance
    cnc = scenarios["cnc_fillet"]
    require_keys_exact(cnc, {"pass_case", "overcut_case"}, "cnc_fillet")

    pc = cnc["pass_case"]
    require_keys_exact(
        pc,
        {
            "r_tool",
            "e_runout",
            "e_defl",
            "r_tool_alpha",
            "dT_min",
            "dT_max",
            "r_fillet",
            "slot_width",
            "expected_eff_radius_max",
            "expected_fillet_margin",
            "expected_slot_margin",
        },
        "cnc_fillet.pass_case",
    )
    p_rt = require_int(pc, "r_tool")
    p_ro = require_int(pc, "e_runout")
    p_df = require_int(pc, "e_defl")
    p_al = require_int(pc, "r_tool_alpha")
    p_tmin = require_int(pc, "dT_min")
    p_tmax = require_int(pc, "dT_max")
    p_rf = require_int(pc, "r_fillet")
    p_sw = require_int(pc, "slot_width")
    require(p_rt > 0 and p_ro >= 0 and p_df >= 0 and p_al >= 0, "cnc pass_case non-negativity violated")
    require(p_tmin <= p_tmax, "cnc pass_case dT_min > dT_max")
    p_eff_min = eff_radius_int(p_rt, p_ro, p_df, p_al, p_tmin)
    p_eff_max = eff_radius_int(p_rt, p_ro, p_df, p_al, p_tmax)
    require(p_eff_min <= p_eff_max <= p_rf, "cnc pass_case fillet clearance failed")
    require(2 * p_eff_max <= p_sw, "cnc pass_case slot clearance failed")
    p_fillet_margin = p_rf - p_eff_max
    p_slot_margin = p_sw - 2 * p_eff_max
    require(require_int(pc, "expected_eff_radius_max") == p_eff_max, "cnc pass eff_radius mismatch")
    require(require_int(pc, "expected_fillet_margin") == p_fillet_margin, "cnc pass fillet_margin mismatch")
    require(require_int(pc, "expected_slot_margin") == p_slot_margin, "cnc pass slot_margin mismatch")

    oc = cnc["overcut_case"]
    require_keys_exact(
        oc,
        {
            "r_tool",
            "e_runout",
            "e_defl",
            "r_tool_alpha",
            "dT_min",
            "dT_max",
            "r_fillet",
            "expected_eff_radius_max",
            "expected_overcut_depth",
        },
        "cnc_fillet.overcut_case",
    )
    o_rt = require_int(oc, "r_tool")
    o_ro = require_int(oc, "e_runout")
    o_df = require_int(oc, "e_defl")
    o_al = require_int(oc, "r_tool_alpha")
    o_tmin = require_int(oc, "dT_min")
    o_tmax = require_int(oc, "dT_max")
    o_rf = require_int(oc, "r_fillet")
    require(o_rt > 0 and o_ro >= 0 and o_df >= 0 and o_al >= 0, "cnc overcut_case non-negativity violated")
    require(o_tmin <= o_tmax, "cnc overcut_case dT_min > dT_max")
    o_eff_max = eff_radius_int(o_rt, o_ro, o_df, o_al, o_tmax)
    require(o_eff_max > o_rf, "cnc overcut_case must strictly overcut fillet")
    o_depth = o_eff_max - o_rf
    require(require_int(oc, "expected_eff_radius_max") == o_eff_max, "cnc overcut eff_radius mismatch")
    require(require_int(oc, "expected_overcut_depth") == o_depth, "cnc overcut_depth mismatch")

    # 5. Fixed-point scaling invariance & IEEE-754 binary64 sign flip
    fps = scenarios["fixed_point_scaling"]
    require_keys_exact(fps, {"scale_factors", "binary64_boundary"}, "fixed_point_scaling")
    scales = fps["scale_factors"]
    require(
        isinstance(scales, list) and len(scales) >= 1 and all(is_exact_int(k) and k > 0 for k in scales),
        "scale_factors must be non-empty positive integers",
    )
    for k in scales:
        opt_k = scale_components(k, opt_cs)
        require(sth_int(opt_k) == k * opt_sth == 0, f"optical scale K={k} S_th failed")
        require(
            worst_case_min_int(k * opt_c0, opt_k, opt_dT_min, opt_dT_max) == k * opt_min,
            f"optical scale K={k} min failed",
        )
        require(
            worst_case_max_int(k * opt_c0, opt_k, opt_dT_min, opt_dT_max) == k * opt_max,
            f"optical scale K={k} max failed",
        )
        sp_k = scale_components(k, spindle_cs := sp_cs)
        require(sth_int(sp_k) == k * sp_sth, f"spindle scale K={k} S_th failed")
        require(
            worst_case_min_int(k * sp_c0, sp_k, sp_dT_min, sp_dT_max) == k * sp_wc_min_box,
            f"spindle scale K={k} min failed",
        )
        require(
            worst_case_max_int(k * sp_c0, sp_k, sp_dT_min, sp_dT_max) == k * sp_wc_max_box,
            f"spindle scale K={k} max failed",
        )
        require(
            clearance_int(k * sp_c0, sp_k, sp_dT_eval, [k * d for d in sp_witness]) == k * sp_witness_val,
            f"spindle scale K={k} witness failed",
        )

    b64 = fps["binary64_boundary"]
    require_keys_exact(
        b64,
        {
            "denom_exp",
            "fl_01_num",
            "fl_02_num",
            "fl_01_plus_02_num",
            "fl_03_num",
            "exact_num_over_10_pow2_55",
            "float_num_over_pow2_55",
        },
        "fixed_point_scaling.binary64_boundary",
    )
    denom_exp = require_int(b64, "denom_exp")
    require(denom_exp == 55, "binary64 denom_exp must be 55")
    denom = 1 << denom_exp
    fl01 = require_int(b64, "fl_01_num")
    fl02 = require_int(b64, "fl_02_num")
    fl01_02 = require_int(b64, "fl_01_plus_02_num")
    fl03 = require_int(b64, "fl_03_num")
    exact_num = require_int(b64, "exact_num_over_10_pow2_55")
    float_num = require_int(b64, "float_num_over_pow2_55")

    # Exact rational arithmetic
    exact_q = Fraction(1, 10) + Fraction(2, 10) - Fraction(3, 10) - Fraction(1, denom)
    require(exact_q == Fraction(-1, denom) and exact_q < 0, "exact Q boundary must be -1/2^55 < 0")
    require((1 + 2 - 3) * denom - 10 == exact_num == -10, "cross-multiplied exact numerator mismatch")

    # Live IEEE-754 binary64 arithmetic & exact dyadic ratio match
    def scaled_num(x: float) -> int:
        n_int, d_int = x.as_integer_ratio()
        require(denom % d_int == 0, f"binary64 denominator {d_int} does not divide 2^{denom_exp}")
        return n_int * (denom // d_int)

    f01 = 0.1
    f02 = 0.2
    f03 = 0.3
    feps = math.ldexp(1.0, -denom_exp)
    f_sum = f01 + f02
    f_res = (f_sum - f03) - feps
    require(scaled_num(f01) == fl01, "fl(0.1) dyadic numerator mismatch")
    require(scaled_num(f02) == fl02, "fl(0.2) dyadic numerator mismatch")
    require(scaled_num(f_sum) == fl01_02, "fl(0.1+0.2) dyadic numerator mismatch")
    require(scaled_num(f03) == fl03, "fl(0.3) dyadic numerator mismatch")
    require(fl01 + fl02 + 1 == fl01_02, "binary64 round-to-nearest-even carry identity failed")
    require(fl01_02 - fl03 - 1 == float_num == 1, "binary64 integer difference mismatch")
    require(scaled_num(f_res) == float_num and f_res > 0.0, "live binary64 sign flip failed")

    return {
        "schema_version": SCHEMA_VERSION,
        "payload_sha256": digest,
        "optical_S_th_nm_per_K": str(opt_sth),
        "optical_worst_case_min_nm": str(opt_min),
        "optical_worst_case_max_nm": str(opt_max),
        "optical_box_width_nm": str(opt_max - opt_min),
        "spindle_S_th_nm_per_K": str(sp_sth),
        "spindle_rss_margin_sq": str(sp_rss_sq),
        "spindle_c0_sq": str(sp_c0_sq),
        "spindle_hybrid_nominal_nm": str(sp_hybrid_nom),
        "spindle_tol_l2_sq": str(sp_tol_l2),
        "spindle_witness_clearance_nm": str(sp_witness_val),
        "spindle_cauchy_schwarz_lhs": str(cs_lhs),
        "spindle_cauchy_schwarz_rhs": str(cs_rhs),
        "serial_same_sign_min_nm": str(same_c_min),
        "serial_same_sign_max_nm": str(same_c_max),
        "serial_opposing_decoupled_min_nm": str(opp_d_min),
        "serial_opposing_coupled_min_nm": str(opp_c_min),
        "serial_opposing_tightening_gain_nm": str(opp_c_min - opp_d_min),
        "cnc_pass_eff_radius_nm": str(p_eff_max),
        "cnc_pass_fillet_margin_nm": str(p_fillet_margin),
        "cnc_pass_slot_margin_nm": str(p_slot_margin),
        "cnc_overcut_eff_radius_nm": str(o_eff_max),
        "cnc_overcut_depth_nm": str(o_depth),
        "scaling_factors_verified": str(len(scales)),
        "binary64_exact_num": str(exact_num),
        "binary64_float_num": str(float_num),
        "status": "VERIFIED",
    }


def main(argv: list[str]) -> int:
    study_dir = pathlib.Path(__file__).resolve().parent.parent
    default_cert = study_dir / "certificate.json"

    if len(argv) >= 2 and argv[1] == "--write":
        target = pathlib.Path(argv[2]) if len(argv) >= 3 else default_cert
        doc = build_canonical_certificate()
        verify_certificate_dict(doc)
        target.write_text(json.dumps(doc, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"wrote={target}")
        print(f"payload_sha256={doc['payload_sha256']}")
        return 0

    target = pathlib.Path(argv[1]) if len(argv) >= 2 else default_cert
    raw = target.read_text(encoding="utf-8")
    doc = json.loads(raw)
    summary = verify_certificate_dict(doc)
    for key, value in summary.items():
        print(f"{key}={value}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main(sys.argv))
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(1)
