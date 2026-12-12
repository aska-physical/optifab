#!/usr/bin/env python3
"""Assertion-free R5 verification and negative-control suite for physical_operators.py."""

from __future__ import annotations

from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import physical_operators as po  # noqa: E402


class TestPhysicalMechanismOperatorsR5(unittest.TestCase):
    def test_omni_roller_positive_and_negative_controls(self) -> None:
        res = po.verify_omni_roller_exact()
        self.assertEqual(res["mecanum_pythagoras_residual"], "0/1")
        self.assertEqual(res["mecanum_parseval_residual"], "0/1")
        self.assertEqual(res["wrong_null_yaw_drift"], ["0/1", "0/1", "-1/1"])
        self.assertEqual(res["deadzone_wheels_min_norm_vs_preload"], [2, 0])
        self.assertEqual(res["minimax_negative_preload_peak"], ["3/1", "2/1"])
        self.assertEqual(res["empty_preload_window_count"], 0)
        self.assertEqual(res["kamm_2d_lateral_disturbance_margin"], "-5/4")
        self.assertEqual(res["hex_bed_disjoint_cells"], 21)
        self.assertEqual(res["cayley_se2_10step_radius_drift"], "0/1")
        self.assertEqual(res["stale_centroid_torque_leak"], "28/1")
        self.assertEqual(res["shared_cell_apollonius_min_scrub"], "2/1")

        # Negative control: non-zero preload strictly increases squared effort over minimum-slip alpha=0.
        v = (Fraction(2, 1), Fraction(-1, 1), Fraction(1, 2))
        u0 = po.mecanum_pinv(v)
        u1 = po.mecanum_with_preload(v, Fraction(1, 3))
        self.assertGreater(sum(x * x for x in u1), sum(x * x for x in u0))

    def test_smith_inerter_exact_and_tid_ode_companion(self) -> None:
        ex = po.verify_smith_inerter_exact()
        self.assertEqual(ex["two_terminal_reaction_sum"], "0/1")
        self.assertEqual(ex["common_mode_invariance_residual"], "0/1")
        self.assertNotEqual(ex["grounded_mass_common_mode_leak"], "0/1")

        ode = po.verify_smith_tid_ode_companion()
        self.assertGreater(float(ode["peak_attenuation_ratio"]), 8.75)
        self.assertGreater(float(ode["settling_5pct_drop_ratio"]), 7.55)
        self.assertLess(float(ode["tid_common_mode_drift"]), 1e-12)
        self.assertGreater(float(ode["grounded_mass_common_mode_drift"]), 2.5)
        self.assertGreater(
            float(ode["undamped_inerter_peak_vs_base"][0]),
            float(ode["undamped_inerter_peak_vs_base"][1]),
        )

    def test_clarke_park_and_kamm_controls(self) -> None:
        cp = po.verify_clarke_park_dq_exact()
        self.assertEqual(cp["sync_dq_cross_axis_error"], "0/1")
        self.assertEqual(cp["desync_d_axis_leak_witness"], "4/1")
        self.assertEqual(cp["regen_roundtrip_efficiency"], "153/200")

        km = po.verify_kamm_torque_vectoring_exact()
        self.assertEqual(km["asymmetric_tv_over_open_ratio"], "5/2")
        self.assertEqual(km["inner_saturated_open_vs_tv"], ["0/1", "12/1"])
        self.assertEqual(km["symmetric_load_gain"], "0/1")

    def test_raft_impedance_and_harrison_nullspace(self) -> None:
        ri = po.verify_raft_and_impedance_exact()
        self.assertEqual(ri["raft_w10_cascaded_gain"], "99/1")
        self.assertEqual(ri["raft_w10_coupled_2dof_gain"], "9701/99")
        self.assertEqual(ri["raft_w8_5_coupled_resonance_degradation"], "975/79")
        self.assertEqual(ri["impedance_matched_gamma"], "0/1")
        self.assertEqual(ri["impedance_mismatch_r_plus_t"], "1/1")
        self.assertEqual(ri["quarter_wave_null"], "0/1")
        self.assertEqual(ri["quarter_wave_detuned_reflection"], "2/13")
        self.assertEqual(ri["quarter_wave_even_harmonic"], "4/1")

        hn = po.verify_harrison_thermal_nullspace_exact()
        self.assertEqual(hn["harrison_2mat_linear_coeff"], "0/1")
        self.assertNotEqual(hn["harrison_2mat_mte_quadratic_coeff"], "0/1")
        self.assertEqual(hn["steel_over_harrison_mte_ratio"], "2240/51")
        self.assertEqual(hn["trimaterial_cramer_linear_coeff"], "0/1")
        self.assertEqual(hn["trimaterial_cramer_quadratic_coeff"], "0/1")
        self.assertEqual(hn["trimaterial_max_drift_m20_p40"], "0/1")

    def test_committed_certificate_tamper_and_symlink_rejection(self) -> None:
        cert_path = STUDY_DIR / "physical_operators_certificate.json"
        self.assertTrue(cert_path.is_file())
        rc = po.main(["--check", str(cert_path), "--json"])
        self.assertEqual(rc, 0)

        with tempfile.TemporaryDirectory() as td:
            tampered = Path(td) / "tampered.json"
            data = json.loads(cert_path.read_text(encoding="utf-8"))
            data["exact_q"]["harrison_thermal_nullspace"]["trimaterial_max_drift_m20_p40"] = "1/1"
            tampered.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="utf-8")
            self.assertEqual(po.main(["--check", str(tampered)]), 1)

            link = Path(td) / "link.json"
            os.symlink(cert_path, link)
            with self.assertRaises(ValueError):
                po.main(["--check", str(link)])

    def test_three_mode_isolated_cli_determinism(self) -> None:
        script = str(STUDY_DIR / "physical_operators.py")
        outputs = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, script, "--standalone", "--json"],
                capture_output=True,
                check=True,
            )
            outputs.append(proc.stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[0], outputs[2])


if __name__ == "__main__":
    unittest.main()
