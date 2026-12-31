#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
F1 and hypercar operators: Hardened unittest suite with 16 negative controls.

Designed to run 3x under:
  - python3 -I -B test_f1_hypercar_operators.py
  - python3 -I -O -B test_f1_hypercar_operators.py
  - python3 -I -B -W error test_f1_hypercar_operators.py
"""

from __future__ import annotations

import copy
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction

STUDY_DIR = pathlib.Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import f1_hypercar_oracle as oracle  # noqa: E402
import f1_hypercar_runner as runner  # noqa: E402
import f1_hypercar_verify as verify  # noqa: E402


class TestF1HypercarOperators(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.exact = oracle.run_all_exact_oracles()
        cls.metrics = runner.run_all_benchmarks()
        cls.criteria = verify.CRITERIA

    def test_01_m1_clustered_multijet_null_knocks_above_cutoff(self) -> None:
        f1 = self.exact["f1_tji"]
        self.assertTrue(f1["knock_separation_exact"])
        self.assertEqual(f1["ratio_center_m1_to_m8"]["num"], 8)
        self.assertEqual(f1["ratio_center_m1_to_m8"]["den"], 1)
        clustered = f1["configs"]["m8_clustered"]
        self.assertFalse(clustered["survives_knock"])
        self.assertGreater(clustered["max_cover_radius"], f1["tau_knock"])
        self.assertEqual(clustered["max_cover_radius"], 88)
        dag = self.metrics["m1_tji_and_freevalve"]["proof_dag_ensemble"]
        self.assertGreaterEqual(dag["reachability_rates"]["m8_equi"], 0.90)
        self.assertGreaterEqual(dag["gain_m8_vs_clustered"], 2.5)

    def test_02_m1_freevalve_finite_slew_obstruction_positive_loss(self) -> None:
        f2 = self.exact["f2_freevalve"]
        self.assertEqual(f2["ratio_bb_to_tri"]["num"], 2)
        self.assertEqual(f2["ratio_bb_to_tri"]["den"], 1)
        self.assertTrue(f2["slew_obstruction_positive"])
        self.assertEqual(f2["slew_loss"], 24)
        self.assertLess(f2["slew_trapezoid_area"], f2["bang_bang_area"])
        self.assertEqual(f2["pneumatic_freq_sq_ratio"]["num"], 4)
        self.assertEqual(f2["pneumatic_freq_sq_ratio"]["den"], 1)
        fv_sin = self.metrics["m1_tji_and_freevalve"]["freevalve_vs_half_sine"]
        self.assertGreaterEqual(fv_sin["ratio_bang_bang_to_sine"], 1.50)

    def test_03_m2_homogeneous_sensitivity_zero_costate_gain(self) -> None:
        hom = self.exact["f3_kkt_costate"]["homogeneous_null"]
        self.assertTrue(hom["exact_zero_gain"])
        self.assertEqual(hom["ratio"]["num"], 1)
        self.assertEqual(hom["ratio"]["den"], 1)
        self.assertEqual(hom["d_uniform"]["num"], hom["d_kkt"]["num"])
        self.assertEqual(hom["d_uniform"]["den"], hom["d_kkt"]["den"])

    def test_04_m2_inverted_sensitivity_allocation_strictly_worse(self) -> None:
        sq = self.exact["f3_kkt_costate"]["quantisation_32layer"]
        self.assertEqual(sq["improving_swaps"], 0)
        self.assertTrue(sq["kkt_threshold_holds"])
        self.assertEqual(sq["sum_bits_kkt"], sq["sum_bits_uniform"])
        self.assertEqual(sq["sum_bits_inverted"], sq["sum_bits_uniform"])
        red = Fraction(sq["distortion_reduction_ratio"]["num"], sq["distortion_reduction_ratio"]["den"])
        inv = Fraction(sq["inverted_penalty_ratio"]["num"], sq["inverted_penalty_ratio"]["den"])
        self.assertGreaterEqual(red, Fraction(3, 1))
        self.assertGreaterEqual(inv, Fraction(2, 1))

    def test_05_m2_harvest_efficiency_deadband_blocks_arbitrage(self) -> None:
        hd = self.exact["f3_kkt_costate"]["harvest_deploy_eta_4_5"]
        self.assertTrue(hd["profitable_positive"])
        self.assertTrue(hd["deadband_blocks_arbitrage"])
        self.assertEqual(hd["deadband_optimal_transfer"]["num"], 0)
        self.assertEqual(hd["deadband_optimal_transfer"]["den"], 1)

    def test_06_m3_undamped_inerter_shifts_freq_without_peak_drop(self) -> None:
        fr = self.metrics["m3_smith_inerter"]["frequency_response"]
        self.assertGreaterEqual(fr["tid_peak_reduction_ratio"], 4.0)
        self.assertTrue(fr["undamped_freq_lowered"])
        self.assertTrue(fr["undamped_fails_peak_reduction"])
        self.assertLess(fr["undamped_inerter_omega"], fr["baseline_peak_omega"])
        self.assertGreaterEqual(fr["undamped_inerter_peak"], fr["baseline_peak"])

    def test_07_m3_grounded_mass_breaks_common_mode_invariance(self) -> None:
        f4 = self.exact["f4_smith_inerter"]
        self.assertTrue(f4["action_reaction_exact_zero"])
        self.assertTrue(f4["translation_invariance_exact_zero"])
        self.assertTrue(f4["grounded_mass_breaks_invariance"])
        td = self.metrics["m3_smith_inerter"]["time_domain"]
        self.assertLessEqual(td["tid_max_common_mode_drift"], 1e-12)
        self.assertGreaterEqual(td["grounded_mass_max_common_mode_drift"], 0.10)
        self.assertGreaterEqual(td["tid_settling_reduction_ratio"], 3.0)

    def test_08_m4_kamm_symmetric_load_zero_vectoring_advantage(self) -> None:
        f5 = self.exact["f5_kamm_tv"]
        self.assertTrue(f5["symmetric_null_zero_excess"])
        self.assertEqual(f5["pythagorean_witness"]["ratio"]["num"], 5)
        self.assertEqual(f5["pythagorean_witness"]["ratio"]["den"], 2)
        self.assertEqual(f5["alpha34_ratio"]["num"], 4)
        self.assertEqual(f5["alpha34_ratio"]["den"], 1)

    def test_09_m4_kamm_lateral_saturation_chokes_open_diff_to_zero(self) -> None:
        sat = self.exact["f5_kamm_tv"]["lateral_saturation"]
        self.assertTrue(sat["open_choked_to_zero"])
        self.assertEqual(sat["f_open"]["num"], 0)
        self.assertTrue(sat["tv_retains_outer_capacity"])
        self.assertEqual(sat["f_tv"]["num"], 12)

    def test_10_m4_venturi_unclamped_stall_cliff_porpoises_forever(self) -> None:
        vd = self.exact["f6_venturi_helmholtz_axial"]["venturi_discrete"]
        self.assertTrue(vd["unclamped_porpoises_forever"])
        self.assertEqual(vd["unclamped_min_step_amp_100steps"]["num"], 15)
        self.assertEqual(vd["clamped_fixed_point_residual"]["num"], 0)
        self.assertTrue(vd["damped_below_1e_6"])
        ode = self.metrics["m4_kamm_venturi_helmholtz_axial"]["venturi_continuous_ode"]
        self.assertLessEqual(ode["low_gain_stable"]["tail_amp"], 1e-4)
        self.assertGreaterEqual(ode["high_gain_porpoising"]["tail_amp"], 0.15)
        self.assertLessEqual(ode["active_damping_cure"]["tail_amp"], 1e-4)
        self.assertLessEqual(ode["floor_clamp_cure"]["tail_amp"], 1e-4)
        # Supercritical obstruction: active damping alone cannot stabilize above saddle-node G_sn
        self.assertGreaterEqual(ode["supercritical_damping_only_obstruction"]["tail_amp"], 0.15)
        self.assertLessEqual(ode["supercritical_floor_clamp_cure"]["tail_amp"], 1e-4)

    def test_11_m4_helmholtz_alternating_phase_cancels_to_zero(self) -> None:
        hh = self.exact["f6_venturi_helmholtz_axial"]["helmholtz_phase"]
        self.assertEqual(hh["energy_ratio"]["num"], 8)
        self.assertEqual(hh["energy_ratio"]["den"], 1)
        self.assertTrue(hh["alternating_cancels_zero"])
        self.assertEqual(hh["alternating_sum"]["num"], 0)
        self.assertEqual(hh["alternating_energy"]["num"], 0)

    def test_12_m4_axial_flux_slender_drum_loses_leverage(self) -> None:
        ax = self.exact["f6_venturi_helmholtz_axial"]["axial_flux_leverage"]
        self.assertTrue(ax["pancake_dominates"])
        self.assertTrue(ax["square_equal"])
        self.assertTrue(ax["slender_obstruction_radial_wins"])
        slender = ax["cases"]["slender_1_to_3"]["ratio"]
        self.assertEqual(slender["num"], 1)
        self.assertEqual(slender["den"], 3)

    def test_13_oracle_float_and_alias_ast_injection_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            # Case A: literal float injection
            (root / "f1_hypercar_oracle.py").write_text("from fractions import Fraction\nx = 1.5\n", encoding="utf-8")
            with self.assertRaises(verify.VerifyError) as ctx1:
                verify.audit_pure_q_oracle_ast(root)
            self.assertEqual(ctx1.exception.code, "ORACLE_FLOAT_CONSTANT")

            # Case B: float builtin / alias bypass
            (root / "f1_hypercar_oracle.py").write_text("from fractions import Fraction\nf = [float][0]\n", encoding="utf-8")
            with self.assertRaises(verify.VerifyError) as ctx2:
                verify.audit_pure_q_oracle_ast(root)
            self.assertEqual(ctx2.exception.code, "ORACLE_FORBIDDEN_NAME")

            # Case C: division operator `/` injection
            (root / "f1_hypercar_oracle.py").write_text("from fractions import Fraction\nx = 3 / 2\n", encoding="utf-8")
            with self.assertRaises(verify.VerifyError) as ctx3:
                verify.audit_pure_q_oracle_ast(root)
            self.assertEqual(ctx3.exception.code, "ORACLE_FORBIDDEN_OP")

            # Case D: aliased import bypass (`from fractions import Fraction as F`)
            (root / "f1_hypercar_oracle.py").write_text("from fractions import Fraction as F\n", encoding="utf-8")
            with self.assertRaises(verify.VerifyError) as ctx4:
                verify.audit_pure_q_oracle_ast(root)
            self.assertEqual(ctx4.exception.code, "ORACLE_FORBIDDEN_IMPORT_NAME")

            # Case E: duplicate function definition in nested branch
            (root / "f1_hypercar_oracle.py").write_text(
                "from fractions import Fraction\ndef g():\n  return 1\ndef g():\n  return 2\n",
                encoding="utf-8",
            )
            with self.assertRaises(verify.VerifyError) as ctx5:
                verify.audit_pure_q_oracle_ast(root)
            self.assertEqual(ctx5.exception.code, "AST_DUP_DEF")

    def test_14_oracle_duplicate_json_key_nan_and_symlink_rejected(self) -> None:
        # Duplicate JSON key
        with self.assertRaises(verify.VerifyError) as c1:
            verify.loads_strict_json('{"a": 1, "a": 2}')
        self.assertEqual(c1.exception.code, "JSON_DUP_KEY")

        # NaN / Infinity / underflow-to-zero
        with self.assertRaises(verify.VerifyError) as c2:
            verify.loads_strict_json('{"a": NaN}')
        self.assertEqual(c2.exception.code, "JSON_NONFINITE_CONST")

        with self.assertRaises(verify.VerifyError) as c3:
            verify.loads_strict_json('{"a": 1e999}')
        self.assertEqual(c3.exception.code, "JSON_NONFINITE_FLOAT")

        with self.assertRaises(verify.VerifyError) as c4:
            verify.loads_strict_json('{"a": 1e-999}')
        self.assertEqual(c4.exception.code, "JSON_UNDERFLOW_ZERO")

        # bool vs int strict JSON equality rejection
        self.assertFalse(verify._strict_json_eq(True, 1))
        self.assertFalse(verify._strict_json_eq(False, 0))
        self.assertFalse(verify._strict_json_eq(-0.0, 0.0))

        # Symlink & FIFO refused fail-closed
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            real_f = root / "real.txt"
            real_f.write_text("ok\n", encoding="utf-8")
            link_f = root / "link.txt"
            os.symlink(real_f, link_f)
            with self.assertRaises(verify.VerifyError):
                verify.read_regular_bytes_nofollow(root, pathlib.Path("link.txt"))
            with self.assertRaises(verify.VerifyError):
                verify.audit_workspace_hygiene(root)

    def test_15_lean_sorry_axiom_propext_and_rogue_py_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            shutil.copytree(STUDY_DIR / "lean", root / "lean", ignore=shutil.ignore_patterns(".lake"))

            # Inject `sorry`
            bad_lib = (root / "lean" / "F1HypercarOperators.lean").read_text(encoding="utf-8") + "\ntheorem bad_s : 1 = 2 := by sorry\n"
            (root / "lean" / "F1HypercarOperators.lean").write_text(bad_lib, encoding="utf-8")
            with self.assertRaises(verify.VerifyError) as c1:
                verify.audit_lean_library(root, self.criteria["gates"]["lean"], run_live=False)
            self.assertEqual(c1.exception.code, "LEAN_SORRY")

            # Restore and inject `axiom`
            shutil.copyfile(STUDY_DIR / "lean" / "F1HypercarOperators.lean", root / "lean" / "F1HypercarOperators.lean")
            bad_ax = (root / "lean" / "F1HypercarOperators.lean").read_text(encoding="utf-8") + "\naxiom bad_ax : False\n"
            (root / "lean" / "F1HypercarOperators.lean").write_text(bad_ax, encoding="utf-8")
            with self.assertRaises(verify.VerifyError) as c2:
                verify.audit_lean_library(root, self.criteria["gates"]["lean"], run_live=False)
            self.assertEqual(c2.exception.code, "LEAN_AXIOM")

            # Restore and inject signature-level `let` binding
            shutil.copyfile(STUDY_DIR / "lean" / "F1HypercarOperators.lean", root / "lean" / "F1HypercarOperators.lean")
            bad_let = (root / "lean" / "F1HypercarOperators.lean").read_text(encoding="utf-8") + "\ntheorem bad_let : let x := 1; x = 1 := rfl\n"
            (root / "lean" / "F1HypercarOperators.lean").write_text(bad_let, encoding="utf-8")
            with self.assertRaises(verify.VerifyError) as c3:
                verify.audit_lean_library(root, self.criteria["gates"]["lean"], run_live=False)
            self.assertEqual(c3.exception.code, "FAIL_TYPE_SIG_LOCAL_BINDING")

            # Rogue stdlib-shadowing .py in root rejected
            (root / "f1_hypercar_oracle.py").write_text("from fractions import Fraction\n", encoding="utf-8")
            (root / "fractions.py").write_text("class Fraction:\n  pass\n", encoding="utf-8")
            with self.assertRaises(verify.VerifyError) as c4:
                verify.audit_pure_q_oracle_ast(root)
            self.assertEqual(c4.exception.code, "ROGUE_PY_FILE")

    def test_16_criteria_gate_tamper_and_static_lean_fail_closed(self) -> None:
        # An unattainable distortion threshold must fail the allocation gate.
        tampered = copy.deepcopy(self.criteria)
        tampered["gates"]["allocation"]["min_quantisation_distortion_reduction"] = 1000.0
        oracle_a = verify.audit_pure_q_oracle_ast(STUDY_DIR)
        lean_static = verify.audit_lean_library(STUDY_DIR, tampered["gates"]["lean"], run_live=False)
        hyg = verify.audit_workspace_hygiene(STUDY_DIR)
        eval_res = verify.evaluate_all_gates(
            tampered,
            self.metrics,
            oracle_a,
            lean_static,
            hyg,
            list(tampered["required_controls"]),
        )
        self.assertFalse(eval_res["gates"]["allocation"])
        self.assertFalse(eval_res["gates"]["lean"])
        self.assertFalse(eval_res["all_gates_pass"])

        # --check --static-lean MUST exit RC=1 fail-closed
        proc = subprocess.run(
            [sys.executable, "-I", "-B", str(STUDY_DIR / "f1_hypercar_verify.py"), "--check", "--static-lean"],
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertEqual(proc.returncode, 1)
        self.assertIn("STATIC_LEAN_FAIL_CLOSED", proc.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
