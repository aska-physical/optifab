#!/usr/bin/env python3
"""Mutation-kill test suite for the athermal tolerance stackup verifier.

Tests >= 70 distinct real mutants spanning:
  - Digest, schema, type, and structural corruption
  - Rehashed semantic counterexamples (valid SHA-256, invalid mathematics)
  - Direct formula/algorithm bugs against the canonical certificate

Requires 100% kill rate across -I -B, -I -O -B, and -I -B -W error.
Zero bare asserts.
"""

from __future__ import annotations

import copy
import json
import math
import pathlib
import subprocess
import sys
import tempfile
from typing import Any, Callable

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import verify_athermal_tolerance as v  # noqa: E402


def rehash(doc: dict[str, Any]) -> dict[str, Any]:
    doc["payload_sha256"] = v.sha256_hex(v.canonical_json_bytes(doc["payload"]))
    return doc


def make_rehashed_mutant(
    base: dict[str, Any], mutator: Callable[[dict[str, Any]], None]
) -> dict[str, Any]:
    clone = copy.deepcopy(base)
    mutator(clone["payload"])
    return rehash(clone)


def build_certificate_mutants(base: dict[str, Any]) -> list[tuple[str, dict[str, Any]]]:
    mutants: list[tuple[str, dict[str, Any]]] = []

    def add_raw(name: str, fn: Callable[[dict[str, Any]], None]) -> None:
        clone = copy.deepcopy(base)
        fn(clone)
        mutants.append((name, clone))

    def add_rehashed(name: str, fn: Callable[[dict[str, Any]], None]) -> None:
        mutants.append((name, make_rehashed_mutant(base, fn)))

    # --- Group A: Digest, root, schema, and type integrity (14 mutants) ---
    add_raw("digest_flip_last_char", lambda d: d.__setitem__(
        "payload_sha256", d["payload_sha256"][:-1] + ("0" if d["payload_sha256"][-1] != "0" else "1")
    ))
    add_raw("digest_truncated", lambda d: d.__setitem__("payload_sha256", d["payload_sha256"][:32]))
    add_raw("digest_missing", lambda d: d.pop("payload_sha256"))
    add_raw("root_extra_key", lambda d: d.__setitem__("extra", 1))
    add_raw("unhashed_c0_bump", lambda d: d["payload"]["scenarios"]["optical_bench_athermal"].__setitem__("c0", 10001))
    add_rehashed("schema_version_bump", lambda p: p.__setitem__("schema_version", "2.0.0"))
    add_rehashed("unit_length_mm", lambda p: p["unit_convention"].__setitem__("length", "mm"))
    add_rehashed("unit_cte_ppm", lambda p: p["unit_convention"].__setitem__("cte", "1_ppm_per_K"))
    add_rehashed("unit_extra_field", lambda p: p["unit_convention"].__setitem__("mass", "kg"))
    add_rehashed("missing_cnc_scenario", lambda p: p["scenarios"].pop("cnc_fillet"))
    add_rehashed("bool_disguised_as_int_sign", lambda p: p["scenarios"]["optical_bench_athermal"]["components"][0].__setitem__("sign", True))
    add_rehashed("float_disguised_as_int_c0", lambda p: p["scenarios"]["optical_bench_athermal"].__setitem__("c0", 10000.0))
    add_rehashed("invalid_component_sign_zero", lambda p: p["scenarios"]["optical_bench_athermal"]["components"][0].__setitem__("sign", 0))
    add_rehashed("invalid_component_sign_two", lambda p: p["scenarios"]["optical_bench_athermal"]["components"][0].__setitem__("sign", 2))

    # --- Group B: Optical bench athermalization & box enclosure (14 mutants) ---
    add_rehashed("opt_nonpositive_length", lambda p: p["scenarios"]["optical_bench_athermal"]["components"][0].__setitem__("len", 0))
    add_rehashed("opt_negative_alpha", lambda p: p["scenarios"]["optical_bench_athermal"]["components"][0].__setitem__("alpha", -1))
    add_rehashed("opt_negative_half_tol", lambda p: p["scenarios"]["optical_bench_athermal"]["components"][0].__setitem__("half_tol", -10))
    add_rehashed("opt_empty_components", lambda p: p["scenarios"]["optical_bench_athermal"].__setitem__("components", []))
    add_rehashed("opt_inverted_dT_range", lambda p: (
        p["scenarios"]["optical_bench_athermal"].__setitem__("dT_min", 65),
        p["scenarios"]["optical_bench_athermal"].__setitem__("dT_max", -60),
    ))
    add_rehashed("opt_degenerate_dT_range", lambda p: p["scenarios"]["optical_bench_athermal"].__setitem__("dT_max", -60))
    add_rehashed("opt_break_athermal_len", lambda p: (
        p["scenarios"]["optical_bench_athermal"]["components"][0].__setitem__("len", 11),
        p["scenarios"]["optical_bench_athermal"]["expected"].__setitem__("S_th", 236),
    ))
    add_rehashed("opt_tamper_pos_thermal_sum", lambda p: p["scenarios"]["optical_bench_athermal"]["expected"].__setitem__("pos_thermal_sum", 2361))
    add_rehashed("opt_tamper_tol_half_width", lambda p: p["scenarios"]["optical_bench_athermal"]["expected"].__setitem__("tol_half_width", 3999))
    add_rehashed("opt_tamper_worst_case_min", lambda p: p["scenarios"]["optical_bench_athermal"]["expected"].__setitem__("worst_case_min", 6001))
    add_rehashed("opt_tamper_box_width", lambda p: p["scenarios"]["optical_bench_athermal"]["expected"].__setitem__("box_width", 8002))
    add_rehashed("opt_min_corner_out_of_tol", lambda p: p["scenarios"]["optical_bench_athermal"]["expected"].__setitem__("min_corner_deltas", [-1201, 1500, 1300]))
    add_rehashed("opt_min_corner_wrong_sign", lambda p: p["scenarios"]["optical_bench_athermal"]["expected"].__setitem__("min_corner_deltas", [1200, 1500, 1300]))
    add_rehashed("opt_nonpositive_min_clearance", lambda p: (
        p["scenarios"]["optical_bench_athermal"].__setitem__("c0", 3500),
        p["scenarios"]["optical_bench_athermal"]["expected"].__setitem__("worst_case_min", -500),
        p["scenarios"]["optical_bench_athermal"]["expected"].__setitem__("worst_case_max", 7500),
    ))

    # --- Group C: Spindle RSS under-certification & Cauchy-Schwarz (17 mutants) ---
    add_rehashed("sp_dT_eval_out_of_box", lambda p: p["scenarios"]["spindle_rss_failure"].__setitem__("dT_eval", 41))
    add_rehashed("sp_witness_out_of_tol", lambda p: p["scenarios"]["spindle_rss_failure"].__setitem__("witness_deltas", [1501, 2000, 1000, -1200, 800]))
    add_rehashed("sp_witness_wrong_length", lambda p: p["scenarios"]["spindle_rss_failure"].__setitem__("witness_deltas", [1500, 2000, 1000, -1200]))
    add_rehashed("sp_witness_flipped_sign", lambda p: p["scenarios"]["spindle_rss_failure"].__setitem__("witness_deltas", [-1500, 2000, 1000, -1200, 800]))
    add_rehashed("sp_tamper_S_th", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("S_th", -1440))
    add_rehashed("sp_tamper_thermal_shift", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("thermal_shift_eval", -57761))
    add_rehashed("sp_tamper_tol_l2_sq", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("tol_l2_sq", 9330001))
    add_rehashed("sp_tamper_thermal_l2_sq", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("thermal_l2_sq", 2066816001))
    add_rehashed("sp_tamper_rss_margin_sq", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("rss_margin_sq", 2076146001))
    add_rehashed("sp_tamper_c0_sq", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("c0_sq", 3844000001))
    add_rehashed("sp_tamper_hybrid_nominal", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("hybrid_nominal_clearance", 4241))
    add_rehashed("sp_tamper_worst_case_loss", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("worst_case_loss", 64259))
    add_rehashed("sp_tamper_wc_eval", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("worst_case_min_at_eval", -2259))
    add_rehashed("sp_tamper_cs_lhs", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("cauchy_schwarz_lhs", 42250001))
    add_rehashed("sp_tamper_cs_rhs", lambda p: p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("cauchy_schwarz_rhs", 46650001))
    add_rehashed("sp_c0_too_large_no_binding", lambda p: (
        p["scenarios"]["spindle_rss_failure"].__setitem__("c0", 70000),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("c0_sq", 70000 * 70000),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("hybrid_nominal_clearance", 70000 - 57760),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("hybrid_nominal_sq", (70000 - 57760) ** 2),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("worst_case_min_at_eval", 70000 - 64260),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("worst_case_min_box", 70000 - 64260),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("worst_case_max_box", 70000 + 14440 + 6500),
    ))
    add_rehashed("sp_c0_too_small_hybrid_fails", lambda p: (
        p["scenarios"]["spindle_rss_failure"].__setitem__("c0", 60000),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("c0_sq", 60000 * 60000),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("hybrid_nominal_clearance", 60000 - 57760),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("hybrid_nominal_sq", (60000 - 57760) ** 2),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("worst_case_min_at_eval", 60000 - 64260),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("worst_case_min_box", 60000 - 64260),
        p["scenarios"]["spindle_rss_failure"]["expected"].__setitem__("worst_case_max_box", 60000 + 14440 + 6500),
    ))

    # --- Group D: Serial Minkowski additivity & cancellation (11 mutants) ---
    add_rehashed("ser_inverted_dT", lambda p: (
        p["scenarios"]["serial_minkowski"].__setitem__("dT_min", 70),
        p["scenarios"]["serial_minkowski"].__setitem__("dT_max", -30),
    ))
    add_rehashed("ser_flip_rib_sign_breaks_same", lambda p: p["scenarios"]["serial_minkowski"]["rib"]["components"][0].__setitem__("sign", -1))
    add_rehashed("ser_flip_strut_sign_breaks_opp", lambda p: p["scenarios"]["serial_minkowski"]["strut"]["components"][0].__setitem__("sign", 1))
    add_rehashed("ser_tamper_same_c_min", lambda p: p["scenarios"]["serial_minkowski"]["expected"].__setitem__("same_sign_coupled_min", -73759))
    add_rehashed("ser_tamper_same_d_min", lambda p: p["scenarios"]["serial_minkowski"]["expected"].__setitem__("same_sign_decoupled_min", -73759))
    add_rehashed("ser_tamper_same_c_max", lambda p: p["scenarios"]["serial_minkowski"]["expected"].__setitem__("same_sign_coupled_max", 213041))
    add_rehashed("ser_tamper_opp_c_min", lambda p: p["scenarios"]["serial_minkowski"]["expected"].__setitem__("opposing_coupled_min", 8861))
    add_rehashed("ser_tamper_opp_d_min", lambda p: p["scenarios"]["serial_minkowski"]["expected"].__setitem__("opposing_decoupled_min", -171139))
    add_rehashed("ser_tamper_opp_c_max", lambda p: p["scenarios"]["serial_minkowski"]["expected"].__setitem__("opposing_coupled_max", 22661))
    add_rehashed("ser_tamper_opp_d_max", lambda p: p["scenarios"]["serial_minkowski"]["expected"].__setitem__("opposing_decoupled_max", 202661))
    add_rehashed("ser_tamper_tightening_gain", lambda p: p["scenarios"]["serial_minkowski"]["expected"].__setitem__("opposing_tightening_gain", 179999))

    # --- Group E: CNC corner-fillet & slot clearance (11 mutants) ---
    add_rehashed("cnc_pass_zero_tool_radius", lambda p: p["scenarios"]["cnc_fillet"]["pass_case"].__setitem__("r_tool", 0))
    add_rehashed("cnc_pass_neg_runout", lambda p: p["scenarios"]["cnc_fillet"]["pass_case"].__setitem__("e_runout", -1))
    add_rehashed("cnc_pass_neg_defl", lambda p: p["scenarios"]["cnc_fillet"]["pass_case"].__setitem__("e_defl", -1))
    add_rehashed("cnc_pass_neg_alpha", lambda p: p["scenarios"]["cnc_fillet"]["pass_case"].__setitem__("r_tool_alpha", -1))
    add_rehashed("cnc_pass_fillet_too_small", lambda p: (
        p["scenarios"]["cnc_fillet"]["pass_case"].__setitem__("r_fillet", 3005539),
        p["scenarios"]["cnc_fillet"]["pass_case"].__setitem__("expected_fillet_margin", -1),
    ))
    add_rehashed("cnc_pass_slot_too_narrow", lambda p: (
        p["scenarios"]["cnc_fillet"]["pass_case"].__setitem__("slot_width", 6011079),
        p["scenarios"]["cnc_fillet"]["pass_case"].__setitem__("expected_slot_margin", -1),
    ))
    add_rehashed("cnc_pass_tamper_eff", lambda p: p["scenarios"]["cnc_fillet"]["pass_case"].__setitem__("expected_eff_radius_max", 3005541))
    add_rehashed("cnc_pass_tamper_fillet_margin", lambda p: p["scenarios"]["cnc_fillet"]["pass_case"].__setitem__("expected_fillet_margin", 4461))
    add_rehashed("cnc_over_fillet_too_large_no_overcut", lambda p: (
        p["scenarios"]["cnc_fillet"]["overcut_case"].__setitem__("r_fillet", 3007160),
        p["scenarios"]["cnc_fillet"]["overcut_case"].__setitem__("expected_overcut_depth", 0),
    ))
    add_rehashed("cnc_over_tamper_eff", lambda p: p["scenarios"]["cnc_fillet"]["overcut_case"].__setitem__("expected_eff_radius_max", 3007161))
    add_rehashed("cnc_over_tamper_depth", lambda p: p["scenarios"]["cnc_fillet"]["overcut_case"].__setitem__("expected_overcut_depth", 2161))

    # --- Group F: Fixed-point scaling & IEEE-754 binary64 boundary (9 mutants) ---
    add_rehashed("scale_empty_factors", lambda p: p["scenarios"]["fixed_point_scaling"].__setitem__("scale_factors", []))
    add_rehashed("scale_zero_factor", lambda p: p["scenarios"]["fixed_point_scaling"].__setitem__("scale_factors", [1, 0, 1000]))
    add_rehashed("scale_neg_factor", lambda p: p["scenarios"]["fixed_point_scaling"].__setitem__("scale_factors", [1, -10, 1000]))
    add_rehashed("b64_wrong_denom_exp", lambda p: p["scenarios"]["fixed_point_scaling"]["binary64_boundary"].__setitem__("denom_exp", 54))
    add_rehashed("b64_wrong_fl01", lambda p: p["scenarios"]["fixed_point_scaling"]["binary64_boundary"].__setitem__("fl_01_num", 3602879701896398))
    add_rehashed("b64_wrong_fl02", lambda p: p["scenarios"]["fixed_point_scaling"]["binary64_boundary"].__setitem__("fl_02_num", 7205759403792795))
    add_rehashed("b64_wrong_fl01_plus_02", lambda p: p["scenarios"]["fixed_point_scaling"]["binary64_boundary"].__setitem__("fl_01_plus_02_num", 10808639105689191))
    add_rehashed("b64_wrong_exact_num", lambda p: p["scenarios"]["fixed_point_scaling"]["binary64_boundary"].__setitem__("exact_num_over_10_pow2_55", 10))
    add_rehashed("b64_wrong_float_num", lambda p: p["scenarios"]["fixed_point_scaling"]["binary64_boundary"].__setitem__("float_num_over_pow2_55", -1))

    return mutants


def run_formula_mutants(base: dict[str, Any]) -> list[tuple[str, bool]]:
    """Direct formula/operator mutants ensuring our exact model detects buggy rules."""
    results: list[tuple[str, bool]] = []
    scenarios = base["payload"]["scenarios"]

    sp = scenarios["spindle_rss_failure"]
    sp_cs = sp["components"]
    sp_c0 = sp["c0"]
    sp_dT = sp["dT_eval"]

    # Formula mutant 1: Using geometric L2 instead of L1 in worst_case_min
    buggy_geom_rss_min = sp_c0 + v.sth_int(sp_cs) * sp_dT - math.isqrt(v.l2_norm_sq_int([c["half_tol"] for c in sp_cs]))
    exact_sp_min = v.worst_case_min_int(sp_c0, sp_cs, sp["dT_min"], sp["dT_max"])
    results.append(("formula_geom_rss_instead_of_l1", buggy_geom_rss_min != exact_sp_min and buggy_geom_rss_min > 0))

    # Formula mutant 2: Ignoring sign of S_th in min_thermal (always multiplying by dT_min)
    buggy_min_th_no_sign = sp_c0 + v.sth_int(sp_cs) * sp["dT_min"] - v.tol_half_width_int(sp_cs)
    results.append(("formula_min_thermal_ignores_sign", buggy_min_th_no_sign != exact_sp_min))

    # Formula mutant 3: Ignoring sign in devSum (summing deltas unsigned)
    buggy_dev_unsigned = sp_c0 + v.sth_int(sp_cs) * sp_dT + sum(sp["witness_deltas"])
    exact_witness = v.clearance_int(sp_c0, sp_cs, sp_dT, sp["witness_deltas"])
    results.append(("formula_devsum_drops_sign", buggy_dev_unsigned != exact_witness))

    # Formula mutant 4: Treating serial opposing-sign sub-assemblies as decoupled Minkowski sum
    ser = scenarios["serial_minkowski"]
    br_c0, br_cs = ser["bracket"]["c0"], ser["bracket"]["components"]
    st_c0, st_cs = ser["strut"]["c0"], ser["strut"]["components"]
    decoupled = v.worst_case_min_int(br_c0, br_cs, ser["dT_min"], ser["dT_max"]) + v.worst_case_min_int(
        st_c0, st_cs, ser["dT_min"], ser["dT_max"]
    )
    coupled = v.worst_case_min_int(br_c0 + st_c0, br_cs + st_cs, ser["dT_min"], ser["dT_max"])
    results.append(("formula_serial_decoupled_false_fail", decoupled < 0 < coupled))

    # Formula mutant 5: CNC dropping thermal expansion term misses overcut
    oc = scenarios["cnc_fillet"]["overcut_case"]
    buggy_cnc_no_th = oc["r_tool"] + oc["e_runout"] + oc["e_defl"]
    results.append(("formula_cnc_drops_thermal_growth", buggy_cnc_no_th <= oc["r_fillet"]))

    # Formula mutant 6: CNC dropping runout+deflection misses overcut
    buggy_cnc_no_runout_defl = oc["r_tool"] + oc["r_tool_alpha"] * oc["dT_max"]
    results.append(("formula_cnc_drops_runout_defl", buggy_cnc_no_runout_defl <= oc["r_fillet"]))

    # Formula mutant 7: CNC checking slot width against 2*r_tool instead of 2*eff_radius
    pc = scenarios["cnc_fillet"]["pass_case"]
    buggy_slot_margin = pc["slot_width"] - 2 * pc["r_tool"]
    results.append(("formula_cnc_slot_uses_nominal_radius", buggy_slot_margin != pc["expected_slot_margin"]))

    return results


def main(argv: list[str]) -> int:
    study_dir = SCRIPT_DIR.parent
    cert_path = study_dir / "certificate.json"
    base = json.loads(cert_path.read_text(encoding="utf-8"))

    c_binary: pathlib.Path | None = None
    if len(argv) == 3 and argv[1] == "--c-binary":
        c_binary = pathlib.Path(argv[2])
    elif len(argv) != 1:
        print(f"Usage: {argv[0]} [--c-binary <path>]", file=sys.stderr)
        return 1

    # Baseline must pass cleanly
    summary = v.verify_certificate_dict(base)
    if summary.get("status") != "VERIFIED":
        print("ERROR: baseline certificate did not verify", file=sys.stderr)
        return 1

    cert_mutants = build_certificate_mutants(base)
    seen_names: set[str] = set()
    killed = 0
    survived: list[str] = []

    for name, mdoc in cert_mutants:
        if name in seen_names:
            print(f"ERROR: duplicate mutant name {name}", file=sys.stderr)
            return 1
        seen_names.add(name)
        try:
            v.verify_certificate_dict(mdoc)
            survived.append(name)
        except (ValueError, KeyError, TypeError):
            killed += 1

    formula_results = run_formula_mutants(base)
    for name, was_killed in formula_results:
        if name in seen_names:
            print(f"ERROR: duplicate mutant name {name}", file=sys.stderr)
            return 1
        seen_names.add(name)
        if was_killed:
            killed += 1
        else:
            survived.append(name)

    total = len(cert_mutants) + len(formula_results)
    print(f"mutants_total={total}")
    print(f"mutants_killed={killed}")
    print(f"mutants_survived={len(survived)}")
    if survived:
        print(f"SURVIVED: {', '.join(survived)}", file=sys.stderr)
        return 1
    if total < 60:
        print(f"ERROR: expected >= 60 mutants, got {total}", file=sys.stderr)
        return 1

    if c_binary is not None:
        c_killed = 0
        c_survived: list[str] = []
        with tempfile.TemporaryDirectory(prefix="athermal_mut_") as tmpdir:
            tmp_cert = pathlib.Path(tmpdir) / "mutant.json"
            for name, mdoc in cert_mutants:
                tmp_cert.write_text(json.dumps(mdoc, sort_keys=True) + "\n", encoding="utf-8")
                proc = subprocess.run(
                    [str(c_binary), str(tmp_cert)],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    check=False,
                )
                if proc.returncode != 0:
                    c_killed += 1
                else:
                    c_survived.append(name)
        print(f"c_mutants_total={len(cert_mutants)}")
        print(f"c_mutants_killed={c_killed}")
        print(f"c_mutants_survived={len(c_survived)}")
        if c_survived:
            print(f"C_SURVIVED: {', '.join(c_survived)}", file=sys.stderr)
            return 1

    print("mutation_suite=PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
