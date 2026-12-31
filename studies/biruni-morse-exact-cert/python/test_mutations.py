#!/usr/bin/env python3
"""Non-tautological mutation suite for the Python verifier and C11 oracle.

Usage:
  python3 -I -B test_mutations.py <certificate.json> [--c-binary <path>]

Zero bare assert statements. Tests 28 certificate mutations (each expected to be
rejected by both the Python verifier and the C11 oracle when provided) plus 10
direct API guard tests covering boundary conditions and singular poles.
"""

from __future__ import annotations

import copy
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any, Callable

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import morse_biruni_cert as mb
import verify_biruni_morse as vbm


def _bump_pair(pair: list[str], delta_num: int = 1, delta_den: int = 1000) -> list[str]:
    val = mb.pair_to_q(pair) + Q(delta_num, delta_den)
    return mb.q_to_pair(val)


def _scale_row(mat: list[list[list[str]]], row_idx: int, factor: int) -> None:
    for j in range(len(mat[row_idx])):
        val = mb.pair_to_q(mat[row_idx][j]) * Q(factor)
        mat[row_idx][j] = mb.q_to_pair(val)


def _build_json_mutants(base_cert: dict[str, Any]) -> list[tuple[str, str]]:
    """Return list of (mutant_name, json_text) pairs."""
    mutants: list[tuple[str, str]] = []

    def add_dict_mutant(name: str, mutate_fn: Callable[[dict[str, Any]], None]) -> None:
        c = copy.deepcopy(base_cert)
        mutate_fn(c)
        mutants.append((name, json.dumps(c)))

    # 1. Wrong schema_version
    add_dict_mutant("bad_schema_version", lambda c: c.__setitem__("schema_version", "biruni-morse-v999"))

    # 2. Wrong matrix_dim
    add_dict_mutant("bad_matrix_dim", lambda c: c.__setitem__("matrix_dim", 5))

    # 3. Raw float literal injected in JSON (parse_float / C float guard)
    c_flt = copy.deepcopy(base_cert)
    c_flt["empirical_telemetry"]["injected_float_marker"] = 1.25
    mutants.append(("json_float_literal", json.dumps(c_flt)))

    # 4. Bare NaN constant injected in JSON (parse_constant / C token guard)
    c_nan = copy.deepcopy(base_cert)
    c_nan["empirical_telemetry"]["injected_nan_marker"] = float("nan")
    mutants.append(("json_nan_constant", json.dumps(c_nan, allow_nan=True)))

    # 4. Missing required top-level section
    add_dict_mutant("missing_biruni_3d", lambda c: c.pop("biruni_3d"))

    # 5. Asymmetric pose stiffness matrix
    def mut_pose_asym(c: dict[str, Any]) -> None:
        c["pose_cases"][0]["H"][0][1] = _bump_pair(c["pose_cases"][0]["H"][0][1])

    add_dict_mutant("pose_asymmetric_H", mut_pose_asym)

    # 6. Tampered pose inertia
    def mut_pose_inertia(c: dict[str, Any]) -> None:
        c["pose_cases"][0]["inertia"] = [5, 1, 0]

    add_dict_mutant("pose_tampered_inertia", mut_pose_inertia)

    # 7. Pose morse_index inconsistent with inertia[2]
    def mut_pose_morse(c: dict[str, Any]) -> None:
        c["pose_cases"][0]["morse_index"] = 1

    add_dict_mutant("pose_morse_mismatch", mut_pose_morse)

    # 8. Tampered pose determinant
    def mut_pose_det(c: dict[str, Any]) -> None:
        c["pose_cases"][0]["det_H"] = _bump_pair(c["pose_cases"][0]["det_H"], 1, 1)

    add_dict_mutant("pose_tampered_det", mut_pose_det)

    # 9. Non-unimodular Q_cong (det = +/- 2)
    def mut_pose_q_non_unimod(c: dict[str, Any]) -> None:
        _scale_row(c["pose_cases"][0]["Q_cong"], 0, 2)

    add_dict_mutant("pose_q_non_unimodular", mut_pose_q_non_unimod)

    # 10. Duplicate pose case name
    def mut_pose_dup(c: dict[str, Any]) -> None:
        c["pose_cases"][1]["name"] = c["pose_cases"][0]["name"]

    add_dict_mutant("pose_duplicate_name", mut_pose_dup)

    # 11. Truncated pose_cases below minimum count
    add_dict_mutant("pose_truncated_list", lambda c: c.__setitem__("pose_cases", c["pose_cases"][:14]))

    # 12. Non-positive box radius
    def mut_box_zero_rad(c: dict[str, Any]) -> None:
        c["box_cases"][0]["rad"] = ["0", "1"]

    add_dict_mutant("box_zero_radius", mut_box_zero_rad)

    # 13. CERTIFIED box with tampered inertia
    def mut_box_cert_inertia(c: dict[str, Any]) -> None:
        for b in c["box_cases"]:
            if b["status"] == "CERTIFIED":
                b["inertia"] = [5, 0, 1]
                b["morse_index"] = 1
                break

    add_dict_mutant("box_certified_tampered_inertia", mut_box_cert_inertia)

    # 14. UNDECIDED box falsely claiming CERTIFIED
    def mut_box_undec_as_cert(c: dict[str, Any]) -> None:
        for b in c["box_cases"]:
            if b["status"] == "UNDECIDED":
                b["status"] = "CERTIFIED"
                b["inertia"] = [6, 0, 0]
                b["morse_index"] = 0
                break

    add_dict_mutant("box_undecided_claims_certified", mut_box_undec_as_cert)

    # 15. UNDECIDED box carrying non-null inertia
    def mut_box_undec_nonnull(c: dict[str, Any]) -> None:
        for b in c["box_cases"]:
            if b["status"] == "UNDECIDED":
                b["inertia"] = [6, 0, 0]
                break

    add_dict_mutant("box_undecided_nonnull_inertia", mut_box_undec_nonnull)

    # 16. CERTIFIED box falsely downgraded to UNDECIDED
    def mut_box_cert_as_undec(c: dict[str, Any]) -> None:
        for b in c["box_cases"]:
            if b["status"] == "CERTIFIED":
                b["status"] = "UNDECIDED"
                b["inertia"] = None
                b["morse_index"] = None
                break

    add_dict_mutant("box_certified_claims_undecided", mut_box_cert_as_undec)

    # 17. Null matrix non-unimodular Q_cong (singular row 0)
    def mut_null_q_sing(c: dict[str, Any]) -> None:
        _scale_row(c["null_cases"][0]["Q_cong"], 0, 0)

    add_dict_mutant("null_q_singular", mut_null_q_sing)

    # 18. Null matrix tampered inertia
    def mut_null_inertia(c: dict[str, Any]) -> None:
        orig = c["null_cases"][0]["inertia"]
        new_in = [orig[2], orig[1], orig[0]]
        if new_in == orig:
            new_in = [max(0, orig[0] - 1), orig[1] + 1, orig[2]]
        c["null_cases"][0]["inertia"] = new_in
        c["null_cases"][0]["morse_index"] = new_in[2]

    add_dict_mutant("null_tampered_inertia", mut_null_inertia)

    # 19. Al-Biruni 1D tampered dual shadow (s * s' != h^2)
    def mut_b1_dual(c: dict[str, Any]) -> None:
        c["biruni_1d"][0]["s_dual"] = _bump_pair(c["biruni_1d"][0]["s_dual"], 1, 7)

    add_dict_mutant("biruni_1d_tampered_dual", mut_b1_dual)

    # 20. Al-Biruni 1D singular zero shadow (s = 0)
    def mut_b1_zero_s(c: dict[str, Any]) -> None:
        c["biruni_1d"][0]["s"] = ["0", "1"]

    add_dict_mutant("biruni_1d_zero_shadow", mut_b1_zero_s)

    # 21. Al-Biruni 1D negative geometric shadow (s < 0 rejected in positive-shadow certificate)
    def mut_b1_neg_s(c: dict[str, Any]) -> None:
        c["biruni_1d"][0]["s"] = ["-1", "1"]
        c["biruni_1d"][0]["s_dual"] = mb.q_to_pair(-mb.pair_to_q(c["biruni_1d"][0]["h"]) ** 2)

    add_dict_mutant("biruni_1d_negative_shadow", mut_b1_neg_s)

    # 21. Al-Biruni 2D flipped hemisphere regime label
    def mut_b2_regime(c: dict[str, Any]) -> None:
        cur = c["biruni_2d"][0]["regime"]
        c["biruni_2d"][0]["regime"] = "south" if cur != "south" else "north"

    add_dict_mutant("biruni_2d_flipped_regime", mut_b2_regime)

    # 22. Al-Biruni 2D singular pole input (u=0, v=0)
    def mut_b2_pole(c: dict[str, Any]) -> None:
        c["biruni_2d"][0]["u"] = ["0", "1"]
        c["biruni_2d"][0]["v"] = ["0", "1"]

    add_dict_mutant("biruni_2d_singular_pole", mut_b2_pole)

    # 23. Al-Biruni 3D singular origin vector [0, 0, 0]
    def mut_b3_origin(c: dict[str, Any]) -> None:
        c["biruni_3d"][0]["u"] = [["0", "1"], ["0", "1"], ["0", "1"]]

    add_dict_mutant("biruni_3d_singular_origin", mut_b3_origin)

    # 24. Optics symmetry break tampered u_south (u_north * u_south != 1)
    def mut_opt_usouth(c: dict[str, Any]) -> None:
        c["optics_symmetry_break"]["u_south"] = _bump_pair(c["optics_symmetry_break"]["u_south"], 1, 10)

    add_dict_mutant("optics_tampered_u_south", mut_opt_usouth)

    # 25. Optics symmetry break flag set to false
    def mut_opt_flag(c: dict[str, Any]) -> None:
        c["optics_symmetry_break"]["cavity_breaks_flip"] = False

    add_dict_mutant("optics_flag_false", mut_opt_flag)

    # 26. Optics symmetry break tampered residual component
    def mut_opt_res(c: dict[str, Any]) -> None:
        c["optics_symmetry_break"]["res_north_2"] = _bump_pair(c["optics_symmetry_break"]["res_north_2"], 1, 100)

    add_dict_mutant("optics_tampered_residual", mut_opt_res)

    return mutants


def _expect_raises(name: str, fn: Callable[[], Any]) -> None:
    try:
        fn()
    except ValueError:
        return
    raise RuntimeError(f"API guard failed to raise ValueError on {name}")


def _run_api_guards() -> int:
    """Test 10 direct exact-Q API guards and non-trivial algebraic cases."""
    # 1. pair_to_q rejects float-formatted numerator string
    _expect_raises("pair_to_q_float_str", lambda: mb.pair_to_q(["1.5", "1"]))

    # 2. pair_to_q rejects zero denominator
    _expect_raises("pair_to_q_zero_den", lambda: mb.pair_to_q(["3", "0"]))

    # 3. validate_symmetric_matrix rejects asymmetric 2x2
    _expect_raises("asym_2x2", lambda: mb.validate_symmetric_matrix([[Q(1), Q(2)], [Q(3), Q(1)]]))

    # 4. congruent_diagonalize handles pure 2x2 hyperbolic off-diagonal block [[0, 3], [3, 0]]
    res_hyp = mb.congruent_diagonalize([[Q(0), Q(3)], [Q(3), Q(0)]])
    if res_hyp["inertia"] != (1, 0, 1) or res_hyp["det_H"] != Q(-9):
        raise RuntimeError(f"hyperbolic 2x2 lift wrong: {res_hyp}")

    # 5. congruent_diagonalize handles exact 2x2 zero matrix
    res_z = mb.congruent_diagonalize([[Q(0), Q(0)], [Q(0), Q(0)]])
    if res_z["inertia"] != (0, 2, 0) or res_z["det_H"] != Q(0):
        raise RuntimeError(f"zero 2x2 inertia wrong: {res_z}")

    # 6. certify_morse_box rejects inverted bounds H_lo > H_hi
    h_id = [[Q(1), Q(0)], [Q(0), Q(1)]]
    h_hi = [[Q(2), Q(0)], [Q(0), Q(2)]]
    _expect_raises("box_inverted_bounds", lambda: mb.certify_morse_box(h_id, h_hi, h_id))

    # 7. certify_morse_box rejects midpoint outside [H_lo, H_hi]
    h_out = [[Q(5), Q(0)], [Q(0), Q(5)]]
    _expect_raises("box_mid_outside", lambda: mb.certify_morse_box(h_out, h_id, h_hi))

    # 8. biruni_shadow_dual rejects non-positive gnomon and singular zero shadow
    _expect_raises("biruni_1d_zero_h", lambda: mb.biruni_shadow_dual(Q(2), Q(0)))
    _expect_raises("biruni_1d_zero_s", lambda: mb.biruni_shadow_dual(Q(0), Q(1)))
    if mb.biruni_shadow_dual(Q(-2), Q(6)) != Q(-18):
        raise RuntimeError("signed algebraic involution failed on s=-2, h=6")

    # 9. biruni_2d_involution rejects singular pole (0, 0)
    _expect_raises("biruni_2d_pole", lambda: mb.biruni_2d_involution(Q(0), Q(0), Q(1)))

    # 10. biruni_3d_involution rejects singular origin [0, 0, 0]
    _expect_raises("biruni_3d_origin", lambda: mb.biruni_3d_involution([Q(0), Q(0), Q(0)], Q(1)))

    return 10


def _test_python_rejects(json_text: str) -> bool:
    try:
        parsed = json.loads(
            json_text,
            parse_float=vbm._reject_float,
            parse_constant=vbm._reject_float,
        )
        vbm.verify_certificate_dict(parsed)
    except ValueError:
        return True
    return False


def _test_c_rejects(c_bin: Path, tmp_dir: Path, name: str, json_text: str) -> bool:
    mut_path = tmp_dir / f"mut_{name}.json"
    mut_path.write_text(json_text, encoding="utf-8")
    proc = subprocess.run([str(c_bin), str(mut_path)], capture_output=True, text=True)
    # Must reject cleanly with non-zero exit code and NO ASan/UBSan crash output
    if "AddressSanitizer" in proc.stderr or "runtime error:" in proc.stderr:
        raise RuntimeError(f"Sanitizer error on mutant {name}:\n{proc.stderr}")
    return proc.returncode != 0


def main(argv: list[str]) -> int:
    if len(argv) not in (2, 4):
        sys.stderr.write("usage: test_mutations.py <certificate.json> [--c-binary <path>]\n")
        return 2
    cert_path = Path(argv[1])
    c_bin: Path | None = None
    if len(argv) == 4:
        if argv[2] != "--c-binary":
            sys.stderr.write("expected --c-binary <path>\n")
            return 2
        c_bin = Path(argv[3])
        if not c_bin.is_file():
            sys.stderr.write(f"C binary not found: {c_bin}\n")
            return 2

    # Baseline certificate must pass first
    base_text = cert_path.read_text(encoding="utf-8")
    base_cert = json.loads(
        base_text,
        parse_float=vbm._reject_float,
        parse_constant=vbm._reject_float,
    )
    vbm.verify_certificate_dict(base_cert)

    api_ok = _run_api_guards()
    mutants = _build_json_mutants(base_cert)
    py_killed = 0
    c_killed = 0
    survivors: list[str] = []

    with tempfile.TemporaryDirectory(prefix="biruni_morse_mut_") as td:
        tmp_dir = Path(td)
        for name, m_text in mutants:
            if _test_python_rejects(m_text):
                py_killed += 1
            else:
                survivors.append(f"python:{name}")
            if c_bin is not None:
                if _test_c_rejects(c_bin, tmp_dir, name, m_text):
                    c_killed += 1
                else:
                    survivors.append(f"c:{name}")

    if survivors:
        sys.stderr.write(f"MUTATION SURVIVORS: {', '.join(survivors)}\n")
        return 1

    total = len(mutants)
    if c_bin is not None:
        sys.stdout.write(
            f"MUTATION_SUITE PASS PYTHON {py_killed}/{total} C11 {c_killed}/{total} API_GUARDS {api_ok}/{api_ok}\n"
        )
    else:
        sys.stdout.write(f"MUTATION_SUITE PASS PYTHON {py_killed}/{total} API_GUARDS {api_ok}/{api_ok}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
