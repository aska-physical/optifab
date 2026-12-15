"""Counterexamples and negative tests for the operators and verifier."""

from fractions import Fraction
import copy
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

STUDY_DIR = os.path.dirname(os.path.abspath(__file__))
if STUDY_DIR not in sys.path:
    sys.path.insert(0, STUDY_DIR)

import aero_maritime_benchmarks as bench  # noqa: E402
import aero_maritime_oracle as oracle  # noqa: E402
import verify_aero_maritime_operators as verifier  # noqa: E402


class TestAeroMaritimeControls(unittest.TestCase):
    """Numerical falsification and adversarial test suite."""

    def test_s1_ac75_impossibility_wall_d1d2_ge_1(self):
        """No course achieves v_c >= v_w when d1*d2 >= 1 (beta_1 + beta_2 >= pi/2)."""
        s1q = oracle.evaluate_s1_exact_q()
        s1e = bench.run_s1_empirical()
        self.assertEqual(s1q["wall_violation_count"], 0)
        self.assertEqual(s1e["wall_sweep_violations"], 0)
        self.assertLess(s1e["wall_sweep_max_speed_ratio"], 1.0)
        for row in s1q["wall_rows"]:
            self.assertTrue(row["wall_holds"])
        # Gap witness distinguishes linearized (<1) and beam-reach (<1) from exact optimal (>1)
        self.assertTrue(s1q["gap_witness_ok"])
        self.assertEqual(s1q["gap_opt_sq"], "289/225")

    def test_s1_hydrofoil_sub_takeoff_drag_penalty(self):
        """Below takeoff speed (v=1), hydrofoil induced drag exceeds displacement hull drag."""
        s1q = oracle.evaluate_s1_exact_q()
        self.assertTrue(s1q["sub_takeoff_penalty"])
        v1_row = [r for r in s1q["hydrofoil_rows"] if r["v"] == 1][0]
        self.assertFalse(v1_row["foil_wins"])
        v10_row = [r for r in s1q["hydrofoil_rows"] if r["v"] == 10][0]
        self.assertTrue(v10_row["foil_wins"])
        self.assertTrue(s1q["v10_drag_ratio_ge_100"])

    def test_s1_oswatitsch_unequal_split_and_overhead_obstruction(self):
        """Unequal split worsens cubic loss (7/4x) and fixed per-stage overhead degrades high N."""
        s1q = oracle.evaluate_s1_exact_q()
        self.assertTrue(s1q["oswatitsch_zero_residual"])
        self.assertTrue(s1q["unequal_obstruction_ok"])
        self.assertEqual(s1q["skew_ratio"], "7/4")
        self.assertTrue(s1q["overhead_obstruction_ok"])
        c6 = verifier._parse_frac_str(s1q["overhead_cost_n6"])
        c16 = verifier._parse_frac_str(s1q["overhead_cost_n16"])
        self.assertGreater(c16, c6)

    def test_s2_non_coprime_rotor_stator_stacking(self):
        """Synchronous (8,8) and shared-factor (8,12) stack impulses vs coprime (7,11)."""
        s2q = oracle.evaluate_s2_exact_q()
        s2e = bench.run_s2_empirical()
        rows = {(r["B"], r["V"]): r for r in s2q["rotor_rows"]}
        self.assertEqual(rows[(8, 8)]["peak_amp"], 8)
        self.assertEqual(rows[(8, 12)]["peak_amp"], 4)
        self.assertEqual(rows[(7, 11)]["peak_amp"], 1)
        self.assertFalse(rows[(8, 8)]["is_coprime"])
        self.assertFalse(rows[(8, 12)]["is_coprime"])
        self.assertTrue(rows[(7, 11)]["is_coprime"])
        self.assertGreater(s2e["sync_8_8_low_band_tonal_power"], 100.0)
        self.assertGreater(s2e["shared_8_12_low_band_tonal_power"], 10.0)
        self.assertGreater(s2e["coprime_vs_sync_tonal_suppression"], 10.0)

    def test_s2_coupled_2dof_upper_resonance_amplification(self):
        """Coupled 2-DOF raft amplifies worse (>10x) than 1-stage near upper resonance w=8/5."""
        s2q = oracle.evaluate_s2_exact_q()
        self.assertTrue(s2q["w10_gains_ge_90"])
        self.assertTrue(s2q["coupled_resonance_penalty_gt_10"])
        self.assertEqual(s2q["coupled_resonance_penalty"], "975/79")
        t1 = verifier._parse_frac_str(s2q["t1_res"])
        t2 = verifier._parse_frac_str(s2q["t2_dof_res"])
        self.assertGreater(t2, Fraction(1, 1))
        self.assertLess(t1, Fraction(1, 1))

    def test_s2_planform_specular_flash_and_quarterwave_detuning(self):
        """Planform alignment enforces N/k specular-flash trade-off; detuning & even-harmonic break null."""
        s2q = oracle.evaluate_s2_exact_q()
        self.assertTrue(s2q["planform_conservation_ok"])
        self.assertEqual(s2q["planform_protected_leakage"], "0/1")
        self.assertEqual(s2q["planform_spike"], "8/1")
        self.assertTrue(s2q["quarter_wave_ok"])
        self.assertEqual(s2q["quarter_wave_cancel_pow"], "0/1")
        self.assertEqual(s2q["quarter_wave_detuned_pow"], "2/13")
        self.assertEqual(s2q["quarter_wave_even_harm_ratio"], "4/1")

    def test_s3_fbw_bandwidth_cliff_and_low_gain_blowup(self):
        """Actuator bandwidth wa <= p fails even at K=40; low gain K < p fails even at wa=10."""
        s3q = oracle.evaluate_s3_exact_q()
        s3e = bench.run_s3_empirical()
        self.assertTrue(s3q["routh_cases_ok"])
        self.assertEqual(s3q["bw_cliff_c1"], "-1/2")
        self.assertEqual(s3q["low_gain_c0"], "-5/1")
        self.assertLessEqual(s3e["stabilized_rss_tail"], 1e-4)
        self.assertGreaterEqual(s3e["bandwidth_cliff_peak"], 10.0)
        self.assertGreaterEqual(s3e["low_gain_cliff_peak"], 10.0)
        self.assertGreaterEqual(s3e["bode_waterbed_peak_s"], 1.25)

    def test_s3_discrete_sampling_overgain_and_overrelaxed_drag(self):
        """Discrete sampling over-gain (h*b*k >= 2 + h*p) diverges; aft-CG r > 2/(alpha-1) raises drag."""
        s3q = oracle.evaluate_s3_exact_q()
        self.assertTrue(s3q["discrete_overgain_ok"])
        self.assertEqual(s3q["discrete_a_cl"], "-3/2")
        self.assertEqual(s3q["discrete_a_cl_pow6"], "729/64")
        self.assertTrue(s3q["over_relaxation_penalty"])
        self.assertEqual(s3q["d_over_relaxation"], "35/32")

    def test_s4_nyquist_grating_lobe_phantom_peak(self):
        """Spacing d > lambda/2 creates 100%-power phantom grating lobes at exact rational angles."""
        s4q = oracle.evaluate_s4_exact_q()
        s4e = bench.run_s4_empirical()
        self.assertTrue(s4q["nyquist_witness_ok"])
        self.assertLessEqual(s4e["nyquist_d05_max_sidelobe_ratio"], 0.06)
        self.assertGreaterEqual(s4e["alias_d075_phantom_power_ratio"], 0.999999)
        self.assertGreaterEqual(s4e["broadside_d15_plus_ratio"], 0.999999)
        self.assertGreaterEqual(s4e["broadside_d15_minus_ratio"], 0.999999)

    def test_s4_matched_random_phase_null_destroys_coherent_gain(self):
        """Matched random-phase null collapses coherent N^2 power back to ~N."""
        s4e = bench.run_s4_empirical()
        self.assertLessEqual(s4e["random_phase_rel_err_vs_n"], 0.15)
        self.assertGreaterEqual(s4e["random_phase_collapse_ratio"], 10.0)

    def test_oracle_float_ast_injection_rejected(self):
        """Closed-world AST scanner rejects float literals, float(), truediv (/), and f-strings."""
        bad_samples = [
            "from fractions import Fraction\nx = 1.5\n",
            "from fractions import Fraction\nx = float(1)\n",
            "from fractions import Fraction\nx = Fraction(1, 2) / Fraction(3, 4)\n",
            "from fractions import Fraction\nx = f'{1}'\n",
            "from fractions import Fraction\nx = 2 ** 3\n",
            f"from fractions import Fraction\n{verifier.ast.Assert.__name__.lower()} True\n",
        ]
        for sample in bad_samples:
            ok, violations = verifier.audit_pure_q_oracle_ast(sample)
            self.assertFalse(ok, "Expected AST failure for sample: " + sample)
            self.assertGreater(len(violations), 0)

    def test_oracle_alias_and_import_bypass_rejected(self):
        """AST scanner rejects aliased float, json imports, eval/exec, str.format, **kwargs, dup defs."""
        bad_samples = [
            "import json\nx = json.loads('1.5')\n",
            "from json import loads\n",
            "import math as m\n",
            "from fractions import Fraction as F\n",
            "def f():\n    import math\n    return math.gcd(2, 4)\n",
            "def f():\n    return eval('1+1')\n",
            "def f(d):\n    return dict(**d)\n",
            "def f():\n    return '{}'.format(1)\n",
            "def f():\n    return 1\ndef f():\n    return 2\n",
            "import math\nx = math.sin(1)\n",
        ]
        for sample in bad_samples:
            ok, violations = verifier.audit_pure_q_oracle_ast(sample)
            self.assertFalse(ok, "Expected AST bypass rejection for sample: " + sample)
            self.assertGreater(len(violations), 0)

    def test_oracle_duplicate_json_key_and_nonfinite_rejected(self):
        """Strict JSON loader rejects duplicate keys, NaN/Infinity, 1e999, 1e-999, and bool==int."""
        bad_jsons = [
            '{"a": 1, "a": 2}',
            '{"a": NaN}',
            '{"a": Infinity}',
            '{"a": -Infinity}',
            '{"a": 1e999}',
            '{"a": 1e-999}',
            '{"a": 1}\r\n',
        ]
        for raw in bad_jsons:
            with self.assertRaises(verifier.VerificationError):
                verifier.strict_json_loads(raw)
        self.assertFalse(verifier.strict_json_eq(True, 1))
        self.assertFalse(verifier.strict_json_eq(False, 0))
        self.assertFalse(verifier.strict_json_eq(0.0, -0.0))
        self.assertTrue(verifier.strict_json_eq({"k": [1, 2.5, False]}, {"k": [1, 2.5, False]}))

    def test_symlink_and_fifo_refused_and_rogue_py_allowlist(self):
        """Symlink-safe walker refuses symlinks, FIFOs, host leaks, and rogue root .py files."""
        with tempfile.TemporaryDirectory() as td:
            # 1. Symlink refusal
            real_f = os.path.join(td, "real.txt")
            with open(real_f, "w", encoding="utf-8") as fh:
                fh.write("ok\n")
            link_f = os.path.join(td, "link.txt")
            os.symlink(real_f, link_f)
            with self.assertRaises((OSError, verifier.VerificationError)):
                verifier.safe_read_bytes(link_f)
            ok, findings = verifier.audit_workspace_hygiene(td)
            self.assertFalse(ok)
            self.assertTrue(any("SYMLINK" in f for f in findings))
            os.unlink(link_f)

            # 2. FIFO refusal
            fifo_p = os.path.join(td, "pipe.fifo")
            os.mkfifo(fifo_p)
            with self.assertRaises((OSError, verifier.VerificationError)):
                verifier.safe_read_bytes(fifo_p)
            os.unlink(fifo_p)

            # 3. Rogue .py allowlist refusal
            rogue = os.path.join(td, "evil_shadow.py")
            with open(rogue, "w", encoding="utf-8") as fh:
                fh.write("x = 1\n")
            ok2, findings2 = verifier.audit_workspace_hygiene(td)
            self.assertFalse(ok2)
            self.assertTrue(any("ROGUE_ROOT_PY" in f for f in findings2))
            os.unlink(rogue)

            # 4. Actual host-user path leak refusal
            leak_f = os.path.join(td, "leak.txt")
            with open(leak_f, "w", encoding="utf-8") as fh:
                fh.write("path=" + "/ho" + "me/" + "testuser/data\n")
            ok3, findings3 = verifier.audit_workspace_hygiene(td)
            self.assertFalse(ok3)
            self.assertTrue(any("HOST_PATH_LEAK" in f for f in findings3))

    def test_lean_sorry_axiom_propext_classical_rejected(self):
        """Lean static lexer/auditor rejects sorry, axiom, propext, Classical.choice, set_option, packages."""
        lean_src_dir = os.path.join(STUDY_DIR, "lean")
        injections = [
            ("sorry", "\ntheorem bad : 1 = 1 := by sorry\n"),
            ("axiom", "\naxiom bad_ax : False\n"),
            ("propext", "\ntheorem bad_p : True := by exact propext\n"),
            ("Classical.choice", "\ntheorem bad_c : True := by exact Classical.choice\n"),
            ("native_decide", "\ntheorem bad_nd : 1 = 1 := by native_decide\n"),
            ("import Lean", "\nimport Lean\n"),
            ("set_option", "\nset_option maxHeartbeats 1\n"),
        ]
        for label, snippet in injections:
            with tempfile.TemporaryDirectory() as td:
                dst = os.path.join(td, "lean")
                shutil.copytree(lean_src_dir, dst)
                lib_p = os.path.join(dst, "AeroMaritimeOperators.lean")
                with open(lib_p, "a", encoding="utf-8") as fh:
                    fh.write(snippet)
                res = verifier.audit_lean_static(dst)
                self.assertFalse(res["static_ok"], "Expected Lean static audit to reject: " + label)
                self.assertGreater(len(res["findings"]), 0)

        # Also check non-empty lake-manifest packages rejection
        with tempfile.TemporaryDirectory() as td:
            dst = os.path.join(td, "lean")
            shutil.copytree(lean_src_dir, dst)
            man_p = os.path.join(dst, "lake-manifest.json")
            with open(man_p, "w", encoding="utf-8") as fh:
                json.dump({"version": "1.3.0", "packages": [{"name": "mathlib"}]}, fh)
            res = verifier.audit_lean_static(dst)
            self.assertFalse(res["static_ok"])
            self.assertIn("NON_EMPTY_LAKE_PACKAGES", res["findings"])

    def test_threshold_tamper_and_static_lean_fail_closed(self):
        """Verifier detects a stricter theorem threshold and --static-lean fails closed with RC=1."""
        # 1. --static-lean MUST exit RC=1 and NEVER report lean PASS
        proc = subprocess.run(
            [sys.executable, "-I", "-B", os.path.join(STUDY_DIR, "verify_aero_maritime_operators.py"), "--static-lean", "--json"],
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertEqual(proc.returncode, 1)
        payload = verifier.strict_json_loads(proc.stdout)
        self.assertFalse(payload["gates"]["lean"])
        self.assertFalse(payload["overall_pass"])
        self.assertEqual(payload["axiom_verification_mode"], "STATIC_ONLY_UNPROMOTABLE")

        # 2. A stricter threshold flips gate to FAIL
        thresholds = copy.deepcopy(verifier.THRESHOLDS)
        thresholds["lean"]["min_theorems"] = 999999
        exact_q = oracle.run_all_exact_q_oracles()
        empirical = bench.run_all_empirical_benchmarks()
        lean_static = verifier.audit_lean_static(os.path.join(STUDY_DIR, "lean"))
        fake_live = {
            "live_lean_ran": True,
            "lake_build_rc": 0,
            "lake_warnings": 0,
            "live_empty_axiom_count": lean_static["total_theorems"],
            "expected_theorem_count": lean_static["total_theorems"],
            "nonempty_axiom_lines": [],
            "all_literal_empty_axioms": True,
            "leanchecker_fresh_rc": 0,
            "leanchecker_fresh_ok": True,
        }
        gates, overall = verifier.evaluate_gates(
            thresholds=thresholds,
            lean_static=lean_static,
            lean_live=fake_live,
            exact_q=exact_q,
            empirical=empirical,
            oracle_audited=True,
            hygiene_ok=True,
            control_count=16,
        )
        self.assertFalse(gates["lean"])
        self.assertFalse(overall)


if __name__ == "__main__":
    unittest.main(verbosity=2)
