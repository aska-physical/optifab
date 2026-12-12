"""Independent real-space, Fourier and exact inertia checks."""

import sys
import unittest
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from studies.lattice import supercell
from optifab.lattice import blocks, inertia, release, sectors
from optifab.q import Inertia


def check_intertwining(theta, n):
    """Check H F = F diag(K) over Gaussian integers after clearing denominators."""
    h = supercell.exact_matrix(theta, n)
    k = np.array(blocks(theta, n), dtype=object)
    scale = lcm(*(x.denominator for x in h.flat), *(x.denominator for x in k.flat))

    def integers(a):
        return np.array([x.numerator * (scale // x.denominator) for x in a.flat],
                        dtype=object).reshape(a.shape)

    # Rows of each (site, component) pair act on all three polarizations.
    h = integers(h).reshape(len(h), n**3, 3).transpose(0, 2, 1)
    k = integers(k)
    indices = np.array(sectors(n))
    angles = (indices @ indices.T * (4 // n)) % 4
    for roots in ((1, 0, -1, 0), (0, 1, 0, -1)):
        f = np.array(roots, dtype=object)[angles]
        left = (h @ f).reshape(n**3, 3, 3, n**3).transpose(0, 3, 1, 2)
        np.testing.assert_array_equal(left, f[:, :, None, None] * k)


class TestSupercell(unittest.TestCase):
    def test_fourier_and_spectrum(self):
        rng = np.random.default_rng(2185)
        for n in (1, 2, 4):
            indices = np.array(sectors(n))
            f = np.exp((2j * np.pi / n) * (indices @ indices.T)) / np.sqrt(n**3)
            u = np.kron(f, np.eye(3))
            for _ in range(4):
                x = np.r_[rng.uniform(0.5, 1.5, 3), rng.uniform(-0.1, 0.6, 3)]
                h = supercell.assemble(x, n)
                k = np.array(blocks(tuple(map(Q.from_float, x.tolist())), n), dtype=float)
                expected = np.zeros_like(h)
                for j, block in enumerate(k):
                    expected[3*j:3*j+3, 3*j:3*j+3] = block
                self.assertLess(np.max(np.abs(u.conj().T @ h @ u - expected)), 1e-12)
                delta = np.linalg.eigvalsh(h) - np.sort(np.linalg.eigvalsh(k).ravel())
                self.assertLess(np.max(np.abs(delta)), 1e-12)

    def test_exact_witnesses(self):
        for t, expected in ((Q(1, 8), Inertia(192, 0, 0)), (Q(7, 16), Inertia(188, 4, 0))):
            x = (Q(1),) * 3 + (t,) * 3
            for n, signs in ((2, Inertia(24, 0, 0)), (4, expected)):
                check_intertwining(x, n)
                self.assertEqual(supercell.exact_inertia(x, n), signs)
                self.assertEqual(inertia(x, n), signs)
            self.assertEqual(release(x), expected.is_pos_def)

    def test_zero_and_indefinite_pivots(self):
        for t, signs in ((Q(1, 2), Inertia(21, 0, 3)), (Q(9, 16), Inertia(18, 6, 0))):
            x = (Q(1),) * 3 + (t,) * 3
            self.assertEqual(supercell.exact_inertia(x, 2), signs)
            self.assertEqual(inertia(x, 2), signs)
            self.assertFalse(release(x))
        matrix = [list(map(Q, row)) for row in ((0, 1, 2), (1, 0, -3), (2, -3, 0))]
        self.assertEqual(supercell._inertia(matrix), Inertia(2, 1, 0))


if __name__ == "__main__":
    unittest.main()
