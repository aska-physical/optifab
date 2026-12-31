#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""R5 positive + negative mutation test suite for Caelis-NeDO SO(3) Preconditioner.

Runs in 100% pure Python stdlib under -I -B, -I -O -B, and -I -B -W error
with zero bare assert statements.
"""

from __future__ import annotations

import math
import random
import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import caelis_nedo_precond as cnp


class TestCaelisNedoPrecondR5(unittest.TestCase):
    def test_01_certificate_deterministic_and_valid(self) -> None:
        c1 = cnp.build_exact_q_certificate()
        c2 = cnp.build_exact_q_certificate()
        self.assertEqual(c1, c2)
        self.assertTrue(c1["k1_so3_equivariance_120_haar"]["pass_le_1e12"])
        self.assertTrue(c1["k2_rotated_pcg_benchmarks"]["beats_all_baselines"])
        self.assertEqual(c1["k2_rotated_pcg_benchmarks"]["truss_caelis_unique_iter_counts_across_rotations"], 1)
        self.assertEqual(c1["catches_closed"]["c4_cross_component_spike_drift"], 0.0)
        self.assertEqual(c1["catches_closed"]["c3_zero_gradient_fixed_point_norm"], 0.0)

    def test_02_r5_omega_out_of_spd_range_rejected(self) -> None:
        truss = cnp.make_3d_truss_mesh(nx=3, ny=2, nz=2)
        with self.assertRaises(cnp.VerificationError):
            cnp.CaelisSO3Preconditioner(truss, omega_base=1.5)
        with self.assertRaises(cnp.VerificationError):
            cnp.CaelisSO3Preconditioner(truss, omega_base=-0.2)

    def test_03_r5_non_spd_3x3_block_rejected(self) -> None:
        bad_block = ((1.0, 2.0, 0.0), (2.0, 1.0, 0.0), (0.0, 0.0, 1.0))
        with self.assertRaises(cnp.VerificationError):
            cnp.m_inv_spd(bad_block)

    def test_04_r5_zero_length_edge_rejected(self) -> None:
        with self.assertRaises(cnp.VerificationError):
            cnp.v_unit((0.0, 0.0, 0.0))

    def test_05_r5_cartesian_soft_clip_fails_so3_vs_radial_pass(self) -> None:
        c = math.cos(math.pi / 4.0)
        s = math.sin(math.pi / 4.0)
        R = ((c, -s, 0.0), (s, c, 0.0), (0.0, 0.0, 1.0))
        g = (25.0, 0.0, 0.0)
        # Cartesian fails by >35%
        cart_rot = cnp.soft_clip_cartesian(cnp.m_mv(R, g))
        rot_cart = cnp.m_mv(R, cnp.soft_clip_cartesian(g))
        cart_err = cnp.v_norm(cnp.v_sub(cart_rot, rot_cart)) / cnp.v_norm(rot_cart)
        self.assertGreater(cart_err, 0.35)
        # Radial passes to machine precision
        rad_rot = cnp.soft_clip_radial(cnp.m_mv(R, g))
        rot_rad = cnp.m_mv(R, cnp.soft_clip_radial(g))
        rad_err = cnp.v_norm(cnp.v_sub(rad_rot, rot_rad)) / cnp.v_norm(rot_rad)
        self.assertLess(rad_err, 1e-14)

    def test_06_r5_cayley_coplanar_vs_orthogonal_separation(self) -> None:
        e1, e2, e3 = (1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)
        _, _, _, _, det_orth = cnp.cayley_gram3_invariants(e1, e2, e3)
        self.assertAlmostEqual(det_orth, 1.0, places=15)
        copl = cnp.v_unit((1.0, 2.0, 0.0))
        _, _, _, _, det_copl = cnp.cayley_gram3_invariants(e1, e2, copl)
        self.assertEqual(det_copl, 0.0)

    def test_07_r5_through_pin_two_wing_decoupling(self) -> None:
        """Two free wings meeting only at a central pinned wall have 0 leakage."""
        positions = (
            (-2.0, 0.0, 0.0), (-1.0, 0.0, 0.0), (-1.0, 1.0, 0.0),
            (0.0, 0.0, 0.0), (0.0, 1.0, 0.0),  # pinned wall: vertices 3, 4
            (1.0, 0.0, 0.0), (1.0, 1.0, 0.0), (2.0, 0.0, 0.0),
        )
        edges = (
            cnp.Edge3D(0, 1, 200.0, 5.0), cnp.Edge3D(1, 2, 200.0, 5.0),
            cnp.Edge3D(1, 3, 200.0, 5.0), cnp.Edge3D(2, 4, 200.0, 5.0),
            cnp.Edge3D(3, 5, 200.0, 5.0), cnp.Edge3D(4, 6, 200.0, 5.0),
            cnp.Edge3D(5, 6, 200.0, 5.0), cnp.Edge3D(5, 7, 200.0, 5.0),
        )
        mesh = cnp.Mesh3D(positions, edges, tuple([1.0] * 8), frozenset({3, 4}))
        caelis = cnp.CaelisSO3Preconditioner(mesh)
        self.assertEqual(len(caelis.components), 2)
        g1 = [(1.0, 0.5, -0.25) if i not in mesh.pins else cnp.ZERO3 for i in range(8)]
        g2 = list(g1)
        for i in (5, 6, 7):
            g2[i] = cnp.v_scale(1e4, g2[i])
        gp1 = [cnp.v_scale(0.5, v) for v in g1]
        gp2 = [cnp.v_scale(0.5, v) for v in g2]
        dx = [cnp.v_scale(-0.01, v) for v in g1]
        s1 = caelis.radial_secant_step(g1, gp1, dx)
        s2 = caelis.radial_secant_step(g2, gp2, dx)
        for i in (0, 1, 2):
            self.assertEqual(cnp.v_norm(cnp.v_sub(s1[i], s2[i])), 0.0)
        for p in (3, 4):
            self.assertEqual(s1[p], cnp.ZERO3)
            self.assertEqual(s2[p], cnp.ZERO3)

    def test_08_r5_exact_q_symmetry_and_positive_definiteness(self) -> None:
        e = (Fraction(3), Fraction(4), Fraction(12))
        B = cnp.q_edge_block(Fraction(50), Fraction(2), e)
        self.assertEqual(B, cnp.q_transpose(B))
        for u in ((Fraction(1), Fraction(0), Fraction(0)), (Fraction(-2), Fraction(5), Fraction(3))):
            self.assertGreater(cnp.q_dot(u, cnp.q_mv(B, u)), 0)

    def test_09_r5_symmetry_and_spd_under_random_vectors(self) -> None:
        rng = random.Random(42)
        truss = cnp.make_3d_truss_mesh(nx=3, ny=2, nz=2)
        caelis = cnp.CaelisSO3Preconditioner(truss)
        for _ in range(15):
            u = [cnp.ZERO3 if i in truss.pins else (rng.gauss(0, 1), rng.gauss(0, 1), rng.gauss(0, 1)) for i in range(truss.n_verts)]
            v = [cnp.ZERO3 if i in truss.pins else (rng.gauss(0, 1), rng.gauss(0, 1), rng.gauss(0, 1)) for i in range(truss.n_verts)]
            Mu = caelis.apply(u)
            Mv = caelis.apply(v)
            self.assertGreater(cnp.vec_list_dot(u, Mu), 0.0)
            self.assertAlmostEqual(cnp.vec_list_dot(u, Mv), cnp.vec_list_dot(v, Mu), places=12)

    def test_10_r5_history_scale_reset_idempotent(self) -> None:
        truss = cnp.make_3d_truss_mesh(nx=3, ny=2, nz=2)
        caelis = cnp.CaelisSO3Preconditioner(truss)
        caelis.comp_scales = [42.0 for _ in caelis.comp_scales]
        caelis.reset_history_scales()
        self.assertEqual(caelis.comp_scales, [1.0 for _ in caelis.comp_scales])


if __name__ == "__main__":
    unittest.main()
