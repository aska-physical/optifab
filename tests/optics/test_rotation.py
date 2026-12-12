"""Check the C solver against exact witnesses and a separate numerical fit."""

import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "tests" / "optics")]

import rotation_oracle as oracle
from optifab.optics import align, align_batch, blend, hinge


class RotationTests(unittest.TestCase):
    def close(self, a, b, tol=1e-12):
        self.assertEqual(a.shape, b.shape)
        self.assertLess(np.linalg.norm(a - b, axis=(-1, -2)).max(), tol)

    def test_rational_witnesses(self):
        src = np.array(oracle.RAYS, dtype=float)
        charts = set()
        for case in oracle.cases():
            expected, _ = oracle.check(case)
            charts.add(expected)
            observed = oracle.product(oracle.RAYS, oracle.transpose(case))
            truth = np.array(case, dtype=float)
            result, chart = hinge(truth)
            self.assertEqual(chart, expected)
            self.close(result, truth)
            fit, _ = align(src, observed)
            self.close(fit, truth)
            self.close(fit.T @ fit, np.eye(3))
            self.assertAlmostEqual(np.linalg.det(fit), 1, places=13)
        self.assertEqual(charts, {0, 1, 2, 3})
        # trace = -1/5 activates the primary chart despite kappa^2 = 5.
        self.assertEqual(oracle.check(oracle.cayley(2, 0, 0)), (0, 5))

    def test_bad_witnesses(self):
        # A reflected frame has the same Gram matrix, but fails chirality.
        for case in (((-1, 0, 0), *oracle.E[1:]), ((1, 1, 0), *oracle.E[1:])):
            with self.assertRaises(ValueError):
                oracle.check(case)
            with self.assertRaises(ValueError):
                hinge(case)
        with self.assertRaises(ValueError):
            oracle.check(((1., 0, 0), *oracle.E[1:]))
        with self.assertRaisesRegex(ValueError, "non-zero SDP gap"):
            oracle.check_sdp((1, 0, 0, 0), (oracle.E[1], *oracle.RAYS[1:]))
        with self.assertRaisesRegex(ValueError, "invalid dual witness"):
            oracle.check_sdp((1, 0, 0, 0), oracle.RAYS, Q(1, 2**100))
        with self.assertRaisesRegex(ValueError, "non-zero SDP gap"):
            oracle.check_sdp((1, 0, 0, 0), oracle.RAYS, Q(-1, 2**100))

    def test_seam(self):
        left = np.eye(3)
        right = np.diag([1., -1., -1.])
        for i in range(17):
            expected = oracle.blend_witness(Q(i, 16))
            self.close(blend(left, right, i - 8, 8), np.array(expected, dtype=float))
        # Noncommuting frame change detects the wrong composition order.
        base = np.roll(left, 1, axis=0)
        middle = np.array(oracle.blend_witness(Q(1, 2)), dtype=float)
        self.close(blend(base, right @ base, 0, 8), middle @ base)
        self.close(blend(left, right, -9, 8), left)
        self.close(blend(left, right, 9, 8), right)

    def test_antipodes_and_switch(self):
        rng = np.random.default_rng(72)
        axes = rng.normal(size=(1024, 3))
        axes /= np.linalg.norm(axes, axis=1, keepdims=True)
        turns = 2 * axes[:, :, None] * axes[:, None, :] - np.eye(3)
        src = np.array(oracle.RAYS, dtype=float)
        self.close(align_batch(src, src @ turns), turns)
        for delta in (-1e-13, 0, 1e-13):
            c = -0.75 + delta
            s = np.sqrt(1 - c*c)
            r = np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])
            result, chart = hinge(r)
            self.assertEqual(chart, 0 if delta > 0 else 2)
            self.close(result, r)

    def test_svd_and_robust_regression(self):
        rng = np.random.default_rng(31)
        src = rng.normal(size=(24, 3))
        src /= np.linalg.norm(src, axis=1, keepdims=True)
        dst = rng.normal(size=(128, len(src), 3))
        dst /= np.linalg.norm(dst, axis=2, keepdims=True)
        u, _, vt = np.linalg.svd(dst.swapaxes(1, 2) @ src)
        u[:, :, 2] *= np.linalg.det(u @ vt)[:, None]
        self.close(align_batch(src, dst), u @ vt)

        target = src.copy()
        target[:3] = np.roll(target[:3], 1, axis=1)
        ls, _ = align(src, target)
        robust, _ = align(src, target, huber=0.001)
        self.assertLess(np.linalg.norm(robust - np.eye(3)), np.linalg.norm(ls - np.eye(3)) / 20)

    def test_invalid_or_ambiguous(self):
        eye = np.eye(3)
        pole = np.array([[1., 0, 0], [-1., 0, 0]])
        for invalid in (pole, np.zeros((3, 3)), eye[:1], eye[:, :2], [[np.nan]*3]*3):
            with self.assertRaises(ValueError):
                align(invalid, invalid)
        for value in (-1, np.inf, np.nan):
            with self.assertRaises(ValueError):
                align(eye, eye, huber=value)
            with self.assertRaises(ValueError):
                blend(eye, eye, 0, value)
        with self.assertRaises(ValueError):
            blend(eye, eye, 0, 0)
        with self.assertRaises(ValueError):
            align_batch(eye, [eye, -eye])


if __name__ == "__main__":
    unittest.main()
