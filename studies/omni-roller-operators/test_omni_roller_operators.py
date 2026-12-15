"""Regression tests for the wheel operators and verifier."""

import importlib.util
import os
import shutil
import tempfile
import unittest

STUDY_DIR = os.path.dirname(os.path.abspath(__file__))


def _load_local(name, filename):
    path = os.path.join(STUDY_DIR, filename)
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


VER = _load_local("ver_mod", "verify_omni_roller_operators.py")
ORACLE, ORACLE_AUDITED, _ = VER.load_verified_oracle(STUDY_DIR)
BENCH = _load_local("bench_mod", "omni_roller_benchmarks.py")


class TestOmniRollerR5Controls(unittest.TestCase):
    """16 negative/adversarial R5 falsification controls covering AST, JSON, Lean, and R1-R5 physics."""

    def test_01_oracle_passes_closed_world_ast(self):
        self.assertTrue(ORACLE_AUDITED)
        src, _ = VER.safe_read_text(os.path.join(STUDY_DIR, "omni_roller_oracle.py"))
        ok, viols = VER.audit_pure_q_oracle_ast(src)
        self.assertTrue(ok)
        self.assertEqual(viols, [])

    def test_02_ast_rejects_float_literal_and_truediv_and_pow(self):
        ok1, v1 = VER.audit_pure_q_oracle_ast("def f():\n    return 0.5\n")
        self.assertFalse(ok1)
        self.assertTrue(any("FORBIDDEN_FLOAT" in x for x in v1))
        ok2, v2 = VER.audit_pure_q_oracle_ast("def f(a, b):\n    return a / b\n")
        self.assertFalse(ok2)
        self.assertTrue(any("FORBIDDEN_TRUEDIV" in x for x in v2))
        ok3, v3 = VER.audit_pure_q_oracle_ast("def f(a):\n    return a ** 2\n")
        self.assertFalse(ok3)
        self.assertTrue(any("FORBIDDEN_POW" in x for x in v3))

    def test_03_ast_rejects_forbidden_import_and_bare_assert(self):
        ok1, v1 = VER.audit_pure_q_oracle_ast("import os\ndef f():\n    return 1\n")
        self.assertFalse(ok1)
        self.assertTrue(any("FORBIDDEN_IMPORT" in x for x in v1))
        ok2, v2 = VER.audit_pure_q_oracle_ast("def f(x):\n    assert x > 0\n    return x\n")
        self.assertFalse(ok2)
        self.assertTrue(any("FORBIDDEN_BARE_ASSERT" in x for x in v2))

    def test_04_strict_json_rejects_dup_keys_nan_inf_and_underflow(self):
        with self.assertRaises(VER.VerificationError):
            VER.strict_json_loads('{"a": 1, "a": 2}')
        with self.assertRaises(VER.VerificationError):
            VER.strict_json_loads('{"a": NaN}')
        with self.assertRaises(VER.VerificationError):
            VER.strict_json_loads('{"a": Infinity}')
        with self.assertRaises(VER.VerificationError):
            VER.strict_json_loads('{"a": 1e-400}')

    def test_05_strict_json_eq_rejects_bool_int_and_neg_zero(self):
        self.assertFalse(VER.strict_json_eq(True, 1))
        self.assertFalse(VER.strict_json_eq(False, 0))
        self.assertFalse(VER.strict_json_eq(0.0, -0.0))
        self.assertTrue(VER.strict_json_eq({"a": [1, 2.5]}, {"a": [1, 2.5]}))

    def test_06_lean_lexer_strips_comments_and_catches_injected_sorry_axiom(self):
        with tempfile.TemporaryDirectory(prefix="omni_r5_lean_") as td:
            dst = os.path.join(td, "lean")
            shutil.copytree(os.path.join(STUDY_DIR, "lean"), dst)
            # Clean copy passes static audit
            clean_res = VER.audit_lean_static(dst)
            self.assertTrue(clean_res["static_ok"])
            self.assertGreaterEqual(clean_res["domain_theorems"], 120)
            # Inject sorry into copy -> must fail static audit
            lib_p = os.path.join(dst, "OmniRollerOperators.lean")
            with open(lib_p, "a", encoding="utf-8") as f:
                f.write("\ntheorem bad_sorry : True := by sorry\n")
            bad_res = VER.audit_lean_static(dst)
            self.assertFalse(bad_res["static_ok"])
            self.assertIn("LEAN_SORRY", bad_res["findings"])

    def test_07_lean_static_audit_rejects_nonempty_packages_and_omega(self):
        with tempfile.TemporaryDirectory(prefix="omni_r5_pkg_") as td:
            dst = os.path.join(td, "lean")
            shutil.copytree(os.path.join(STUDY_DIR, "lean"), dst)
            man_p = os.path.join(dst, "lake-manifest.json")
            with open(man_p, "w", encoding="utf-8") as f:
                f.write('{"version":"1.3.0","packages":[{"name":"mathlib"}]}\n')
            res = VER.audit_lean_static(dst)
            self.assertFalse(res["static_ok"])
            self.assertIn("NON_EMPTY_LAKE_PACKAGES", res["findings"])

    def test_08_hygiene_rejects_symlink_rogue_py_and_host_path_leak(self):
        with tempfile.TemporaryDirectory(prefix="omni_r5_hyg_") as td:
            with open(os.path.join(td, "rogue.py"), "w", encoding="utf-8") as f:
                f.write("x = 1\n")
            with open(os.path.join(td, "leak.txt"), "w", encoding="utf-8") as f:
                f.write("/ho" + "me/alice/secret\n")
            os.symlink(os.path.join(td, "leak.txt"), os.path.join(td, "sym.txt"))
            ok, findings = VER.audit_workspace_hygiene(td)
            self.assertFalse(ok)
            self.assertTrue(any("ROGUE_ROOT_PY" in x for x in findings))
            self.assertTrue(any("HOST_PATH_LEAK" in x for x in findings))
            self.assertTrue(any("SYMLINK" in x for x in findings))

    def test_09_r1_pfaffian_wall_blocks_lateral_while_holonomic_succeeds(self):
        r1 = ORACLE.eval_r1_pfaffian_and_holonomy()
        self.assertTrue(r1["pfaffian_all_ok"])
        self.assertEqual(r1["pfaffian_headings_count"], 5)
        self.assertTrue(r1["omni3_pyth_ok"])
        self.assertTrue(r1["omni3_qsqrt3_ok"])
        self.assertTrue(r1["mecanum_synthesis_ok"])
        # Negative control: non-zero lateral residual at every unit heading
        for row in r1["heading_checks"]:
            self.assertEqual(row["lateral_residual"], "1/1")
            self.assertEqual(row["longitudinal_residual"], "0/1")

    def test_10_r2_pythagorean_strict_penalty_and_wrong_null_control(self):
        r2 = ORACLE.eval_r2_nullspace_and_singularities()
        self.assertTrue(r2["pythagorean_all_ok"])
        self.assertTrue(r2["strict_optimality_all_ok"])
        self.assertTrue(r2["projector_algebra_ok"])
        # Wrong-null control n_tilde = (1, 1, -1, -1) MUST fail invariance (causes pure yaw drift -1)
        self.assertTrue(r2["wrong_null_control_ok"])
        self.assertEqual(r2["wrong_null_fwd"], ["0/1", "0/1", "-1/1"])

    def test_11_r2_all_five_roller_alignment_singularity_obstructions(self):
        r2 = ORACLE.eval_r2_nullspace_and_singularities()
        self.assertEqual(r2["mecanum_full_rank"], 3)
        self.assertTrue(r2["singularity_all_ok"])
        self.assertEqual(r2["singularity_count"], 5)
        for w in r2["singularity_witnesses"]:
            self.assertLess(w["rank"], 3)
            self.assertGreater(VER._parse_frac_str(w["min_unreachable_residual_sq"]), 0)

    def test_12_r3_preload_counterexamples_empty_window_and_forced_negative(self):
        r3 = ORACLE.eval_r3_preload_and_kamm()
        self.assertTrue(r3["centers_sum_zero_ok"])
        self.assertTrue(r3["diag_elimination_ok"])
        self.assertTrue(r3["over_violates_kamm"])
        self.assertEqual(r3["over_min_kamm_margin"], "-13/4")
        # Genuine empty feasible window: v=(1,1,0), F=9/4, b=1/2
        self.assertTrue(r3["empty_window_ok"])
        self.assertEqual(r3["empty_window_intervals"], [])
        # Forced-negative minimax witness: v=(1,-1,-1), F=2, b=1/4 -> unique alpha=-1 cuts peak 3 -> 2
        self.assertTrue(r3["forced_neg_ok"])
        self.assertEqual(r3["forced_neg_peak_before"], "3/1")
        self.assertEqual(r3["forced_neg_peak_after"], "2/1")
        # Counterexample: v=(11/4,0,0), F=3, b=1/2 is feasible at alpha=0
        self.assertTrue(r3["counterexample_alpha0_feasible"])

    def test_13_r3_2d_kamm_lateral_disturbance_rejects_scalar_safe_preload(self):
        r3 = ORACLE.eval_r3_preload_and_kamm()
        self.assertTrue(r3["diag_kamm_safe"])
        self.assertTrue(r3["kamm_2d_rejects_scalar_safe"])
        self.assertEqual(r3["kamm_2d_min_margin"], "-5/4")

    def test_14_r4_hex_bed_cayley_zero_drift_vs_euler_and_overlap_handoff(self):
        r4 = ORACLE.eval_r4_hex_roller_bed()
        self.assertTrue(r4["radial_stretch_zero_ok"])
        self.assertTrue(r4["tangential_identity_ok"])
        self.assertTrue(r4["cayley_se2_10step_zero_drift"])
        self.assertTrue(r4["euler_drifts"])
        self.assertTrue(r4["handoff_leak_witness_ok"])
        self.assertEqual(r4["handoff_stale_torque_leak"], "28/1")
        self.assertTrue(r4["overlap_k2_ok"])
        self.assertEqual(r4["overlap_k2_floor"], "2/1")
        self.assertTrue(r4["overlap_k3_ok"])
        self.assertEqual(r4["overlap_k3_floor"], "12/1")

    def test_15_r4_matched_null_controls_collapse_tracking_and_explode_scrub(self):
        r4b = BENCH.run_r4_benchmarks(ORACLE)
        self.assertTrue(r4b["multi_step_sorting"]["separation_positive"])
        nulls = r4b["r5_matched_nulls"]
        self.assertTrue(nulls["uniform_belt_fails"])
        self.assertGreaterEqual(nulls["random_null_trials"], 256)
        self.assertLessEqual(nulls["random_null_max_energy_mismatch"], 1e-12)
        self.assertLessEqual(nulls["random_null_max_mean_vel_mismatch"], 1e-12)
        self.assertGreaterEqual(nulls["random_null_mean_scrub"], 10.0)
        self.assertGreaterEqual(nulls["random_null_mean_omega_err_ratio"], 0.5)
        self.assertEqual(nulls["aligned_1dof_lateral_loss_fraction"], 1.0)

    def test_16_static_lean_mode_fails_closed_never_emits_lean_pass(self):
        doc = VER.evaluate_all_gates(STUDY_DIR, static_lean_only=True)
        self.assertFalse(doc["payload"]["gates"]["lean"])
        self.assertFalse(doc["payload"]["overall_pass"])
        self.assertEqual(doc["payload"]["verification_mode"], "STATIC_LEAN_FAIL_CLOSED")
        self.assertTrue(doc["payload"]["gates"]["kinematics"])
        self.assertTrue(doc["payload"]["gates"]["nullspace"])
        self.assertTrue(doc["payload"]["gates"]["preload"])
        self.assertTrue(doc["payload"]["gates"]["roller_bed"])
        self.assertTrue(doc["payload"]["gates"]["hygiene"])


if __name__ == "__main__":
    unittest.main()
