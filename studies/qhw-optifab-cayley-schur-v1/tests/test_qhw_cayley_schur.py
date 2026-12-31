#!/usr/bin/env python3
"""Unit tests for qhw_cayley_schur (0 bare asserts, 3x -I isolated mode safe)."""
from __future__ import annotations

import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from qhw_cayley_schur.exact_qi_certifier import (
    Qi,
    cayley_from_admittance_qi,
    cayley_from_impedance_qi,
    caves_added_noise_q,
    caves_variance_ratio_q,
    certify_foster_two_node_qi,
    certify_zero_pi_fabrication_q,
    friis_cascade_q,
    generate_certificate,
    qi_mat_inv,
    schur_eliminate_admittance_qi,
    sql_excess_ratio_q,
)


class TestQhwCayleySchur(unittest.TestCase):
    def test_complex_schur_lossless_and_lossy(self) -> None:
        w = Fraction(2)
        C3 = [[Fraction(3), Fraction(-1), Fraction(-1)], [Fraction(-1), Fraction(4), Fraction(-1)], [Fraction(-1), Fraction(-1), Fraction(5)]]
        L3 = [[Fraction(5), Fraction(-1), Fraction(-1)], [Fraction(-1), Fraction(6), Fraction(-2)], [Fraction(-1), Fraction(-2), Fraction(7)]]
        Y_ll = [[Qi(0, -w * C3[i][j] + L3[i][j] / w) for j in range(3)] for i in range(3)]
        res_ll = schur_eliminate_admittance_qi(Y_ll, n_ports=2)
        self.assertTrue(res_ll["reciprocal"])
        self.assertTrue(res_ll["lossless_anti_hermitian"])

        G3 = [[Fraction(1, 2), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1, 3), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1, 4)]]
        Y_ls = [[Y_ll[i][j] + Qi(G3[i][j], 0) for j in range(3)] for i in range(3)]
        res_ls = schur_eliminate_admittance_qi(Y_ls, n_ports=2)
        self.assertTrue(res_ls["reciprocal"])
        self.assertTrue(res_ls["strictly_passive"])

    def test_cayley_impedance_admittance_equivalence_and_minors(self) -> None:
        w = Fraction(3)
        C2 = [[Fraction(2), Fraction(-1)], [Fraction(-1), Fraction(3)]]
        L2 = [[Fraction(5), Fraction(-2)], [Fraction(-2), Fraction(4)]]
        G2 = [[Fraction(2, 5), Fraction(-1, 10)], [Fraction(-1, 10), Fraction(3, 5)]]
        Y_ll = [[Qi(0, -w * C2[i][j] + L2[i][j] / w) for j in range(2)] for i in range(2)]
        Y_ls = [[Y_ll[i][j] + Qi(G2[i][j], 0) for j in range(2)] for i in range(2)]
        z0s = [Fraction(5), Fraction(7)]

        c_ll = cayley_from_admittance_qi(Y_ll, z0s)
        z_ll = cayley_from_impedance_qi(qi_mat_inv(Y_ll), z0s)
        self.assertEqual(c_ll["S"], z_ll["S"])
        self.assertTrue(c_ll["unitary"])
        self.assertTrue(c_ll["reciprocal"])

        c_ls = cayley_from_admittance_qi(Y_ls, z0s)
        z_ls = cayley_from_impedance_qi(qi_mat_inv(Y_ls), z0s)
        self.assertEqual(c_ls["S"], z_ls["S"])
        self.assertTrue(c_ls["strict_contraction"])
        self.assertEqual(
            c_ls["defect_sylvester_minors"],
            [Fraction(181626228720, 38330711780569), Fraction(146059200, 38330711780569)],
        )

    def test_foster_sum_rule(self) -> None:
        C_fos = [[Fraction(5), Fraction(-3)], [Fraction(-3), Fraction(5)]]
        L_fos = [[Fraction(17), Fraction(-15)], [Fraction(-15), Fraction(17)]]
        res = certify_foster_two_node_qi(C_fos, L_fos, Fraction(1), Fraction(4))
        self.assertTrue(res["rank1_residues"])
        self.assertTrue(res["sum_rule_exact"])
        self.assertEqual(res["C_inv"], [["5/16", "3/16"], ["3/16", "5/16"]])

    def test_zero_pi_decoupling_and_fabrication_leakage(self) -> None:
        sym = certify_zero_pi_fabrication_q(Fraction(10), Fraction(1), Fraction(5), Fraction(0), Fraction(0), Fraction(0))
        self.assertEqual(sym["C_theta_zeta"], "0")
        self.assertEqual(sym["L_phi_zeta"], "0")
        self.assertEqual(sym["k_tz_sq"], "0")

        asym = certify_zero_pi_fabrication_q(
            Fraction(10), Fraction(1), Fraction(5),
            Fraction(1, 100), Fraction(1, 100), Fraction(1, 100),
            k_max_sq=Fraction(1, 10000),
        )
        self.assertEqual(asym["C_theta_zeta"], "1/5")
        self.assertEqual(asym["L_phi_zeta"], "-40/9999")
        self.assertEqual(asym["k_tz_sq"], "10/109999")
        self.assertTrue(asym["closed_form_k_tz_sq_verified"])
        self.assertTrue(asym["tolerance_pass"])

    def test_caves_friis_and_sql(self) -> None:
        self.assertEqual(caves_added_noise_q(Fraction(100), Fraction(2)), Fraction(99, 40))
        self.assertEqual(caves_added_noise_q(Fraction(100), Fraction(0)), Fraction(99, 200))
        self.assertEqual(caves_variance_ratio_q(Fraction(100), Fraction(2), Fraction(0)), Fraction(595, 199))
        self.assertEqual(sql_excess_ratio_q(Fraction(1)), Fraction(0))
        self.assertEqual(sql_excess_ratio_q(Fraction(2)), Fraction(1, 4))
        self.assertEqual(sql_excess_ratio_q(Fraction(1, 2)), Fraction(1, 4))

        # First-stage gain strictly reduces Friis total added noise
        low_g = friis_cascade_q([(Fraction(2), Fraction(1, 2)), (Fraction(100), Fraction(30))], Fraction(10))
        high_g = friis_cascade_q([(Fraction(20), Fraction(1, 2)), (Fraction(100), Fraction(30))], Fraction(10))
        self.assertLess(Fraction(high_g["A_tot_exact"]), Fraction(low_g["A_tot_exact"]))

    def test_full_certificate_determinism(self) -> None:
        c1 = generate_certificate()
        c2 = generate_certificate()
        self.assertEqual(c1["payload_sha256"], c2["payload_sha256"])


if __name__ == "__main__":
    unittest.main()
