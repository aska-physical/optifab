"""Independent rational lift, native differential, faults and sampling limits."""

import math
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "tests/optics"), str(ROOT / "studies/optical-metrology")]
import phase
import phase_oracle as oracle
from optifab.optics import NoConsensus, unwrap


class TestPhase(unittest.TestCase):
    def test_exact_and_native(self):
        for pattern in ("clean", "sparse", "dust"):
            with self.subTest(pattern=pattern):
                truth, observed, counts = oracle.fixture(pattern)
                field, turns, bad = oracle.recover(observed)
                self.assertEqual(field, truth)
                self.assertEqual(turns, counts)
                oracle.check(field, observed, turns, bad)
                self.assertEqual(sum(map(sum, bad)), 0 if pattern == "clean" else 156)
                # Convert to binary radians only at the C boundary.
                y = np.array(observed, dtype=np.float64) * math.tau
                fit = unwrap(y, tolerance=1e-7)
                np.testing.assert_allclose(fit.phase, np.array(truth, dtype=np.float64) * math.tau,
                                           rtol=0, atol=1e-11)
                np.testing.assert_array_equal(fit.wraps, counts)
                np.testing.assert_array_equal(fit.outlier, bad)
                oracle.check(truth, observed, fit.wraps.tolist(), fit.outlier.tolist())

    def test_wrong_lift_and_wrong_support(self):
        field, observed, counts = oracle.fixture("dust")
        _, _, bad = oracle.recover(observed)
        counts[10][11] += 1  # A missing pixel must still have the right inferred count.
        with self.assertRaisesRegex(ValueError, "wrong integer lift"):
            oracle.check(field, observed, counts, bad)
        counts[10][11] -= 1
        bad[10][11] = False
        with self.assertRaisesRegex(ValueError, "wrong support"):
            oracle.check(field, observed, counts, bad)

    def test_invalid_or_undersampled(self):
        self.assertEqual(oracle.principal(Q(-1, 2)), Q(1, 2))
        with self.assertRaises(ValueError):
            oracle.recover([[0.0]*5]*5)
        with self.assertRaises(ValueError):
            oracle.recover([[None]*10]*10)
        for y in (np.zeros((4, 6)), np.zeros(10), np.full((8, 8), np.nan),
                  np.full((8, 8), np.inf), np.full((8, 8), 4)):
            with self.assertRaises(ValueError):
                unwrap(y, tolerance=0.01)
        y = np.zeros((32, 32))
        for t in (np.nan, 0, -1, np.pi):
            with self.assertRaises(ValueError):
                unwrap(y, tolerance=t)
        with self.assertRaises(ValueError):
            unwrap(y, y[:8], tolerance=0.01)
        with self.assertRaises(ValueError):
            unwrap(y, y.astype(bool), tolerance=0.01)

    def test_opd_and_baselines(self):
        n = 64
        mask, modes = phase.grid(n)
        # 632.8 nm reflected probe. A height change of λ/2 adds one turn.
        height_nm = 580*modes[0] - 120*modes[1] + 90*modes[2]
        g = 4*np.pi * height_nm / 632.8
        y = phase.principal(g)
        for method in (phase.itoh, phase.poisson):
            e = (method(y)-g)[mask]
            np.testing.assert_allclose(e, np.median(e), rtol=0, atol=1e-8)
        fit = unwrap(y.T, mask.T, tolerance=1e-7)
        np.testing.assert_allclose(fit.phase.T[mask], g[mask], rtol=0, atol=1e-11)
        self.assertTrue(np.isnan(fit.phase.T[~mask]).all())
        self.assertFalse(fit.outlier.any())
        self.assertFalse(fit.wraps.T[~mask].any())

    def test_phase_shift_frames(self):
        rng = np.random.default_rng(333)
        for n in (64, 128):
            mask, _ = phase.grid(n)
            for pattern in ("iid", "cluster"):
                for waves in (2, 8):
                    truth = phase.pupil(rng, n, waves)
                    y = phase.measure(rng, truth)
                    bad, values = phase.damage(rng, mask, 25, pattern)
                    y[bad] = values
                    fit = unwrap(y, mask, tolerance=0.04)
                    offset = np.rint(np.median((fit.phase-truth)[mask]) / math.tau)
                    self.assertLess(np.max(abs((fit.phase-truth)[mask] - offset*math.tau)), 0.02)
                    good = mask & ~bad
                    np.testing.assert_array_equal(fit.wraps[good]-offset,
                                                  np.rint((truth[good]-y[good])/math.tau))
                    self.assertGreater(fit.outlier[bad].mean(), 0.95)
                    self.assertFalse(fit.outlier[good].any())
                    y[good] = rng.permutation(y[good])
                    with self.assertRaises(NoConsensus) as info:
                        unwrap(y, mask, tolerance=0.04)
                    self.assertGreater(info.exception.candidate.outlier[mask].mean(), 0.5)

    def test_nyquist_alias(self):
        x = np.arange(-16, 17)[None, :] + np.zeros((33, 1))
        steep = 1.25*np.pi*x
        folded = -0.75*np.pi*x
        y = phase.principal(steep)
        np.testing.assert_allclose(y, phase.principal(folded), atol=2e-14)
        fit = unwrap(y, tolerance=1e-7)
        np.testing.assert_allclose(fit.phase, folded, atol=1e-11)
        self.assertGreater(np.max(abs(fit.phase-steep)), 90)

    def test_quarter_pupil_ambiguity(self):
        # Opposite slopes of a quarter-turn per pixel agree on even diagonals.
        # A single observation can be within 25% of *both* clean ramps.
        first = second = 0
        for i in range(16):
            for j in range(16):
                a = oracle.principal(Q(i+j, 4))
                b = oracle.principal(Q(-i-j, 4))
                reading = b if (i+j) % 4 == 1 else a
                first += reading != a
                second += reading != b
        self.assertEqual((first, second), (64, 64))

    def test_weak_majority_cannot_authorise_a_lift(self):
        mask, modes = phase.grid(64)
        coeff = [-1.425, -0.014, 1.406, 0.465, 0.201, 1.956, 0.258, 0.481, 0.039, -0.455]
        raw = np.einsum("i,ijk->jk", coeff, modes)
        g = raw * (8*math.tau / np.ptp(raw[mask])) - 2.77
        y = phase.principal(g)
        i, j = np.indices(mask.shape)
        bad = ((i+j) % 4 == 0) & mask
        self.assertEqual(4*bad.sum(), mask.sum())
        y[bad] = phase.principal(y[bad] + np.pi)
        with self.assertRaises(NoConsensus):
            unwrap(y, mask, tolerance=0.04)


if __name__ == "__main__":
    unittest.main()
