"""Differential, optimization and release tests for the supported truss."""

import json
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from optifab import lattice
from optifab.q import Inertia, quad_form
from studies.lattice import benchmark, inverse
from studies.lattice.native import Native


def relative(estimate, reference):
    return np.linalg.norm(estimate - reference) / np.linalg.norm(reference)


class TestLattice(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.native = Native()

    def test_kernel_and_adjoints(self):
        rng = np.random.default_rng(1552)
        errors = np.zeros(4)
        for target in inverse.targets(241, 12):
            q = target.frame
            f, desired = q.T @ target.loads, q.T @ target.desired
            x = np.r_[rng.uniform(1, 2, 3), rng.uniform(-0.1, 0.28, 3)]
            for n in (1, 2, 4):
                python = inverse.python_kernel(x, n)
                c = self.native(x, n)
                components = zip(inverse.assemble(x, n), self.native.assemble(x, n))
                for a, b in (*zip(python, c), *components):
                    errors[0] = max(errors[0], np.max(np.abs(a - b)))
                rational = tuple(map(Q.from_float, x.tolist()))
                exact = np.array(lattice.blocks(rational, n), dtype=float)
                self.assertLess(np.max(np.abs(exact - c[0])), 1e-12)
                step = inverse.evaluate(x, n, self.native, q, f, desired)
                g = inverse.objective(x, c[0][0], f, desired)[1]
                # Check the output in the lab frame against an independent solve.
                u = np.linalg.solve(q @ c[0][0] @ q.T, target.loads)
                self.assertLess(np.max(np.abs(step.response - u)), 1e-12)

                def values(y):
                    trial = inverse.evaluate(y, n, inverse.python_kernel, q, f, desired)
                    return np.array([trial.objective, inverse.python_kernel(y, n)[1], trial.loss])

                h = 5e-6
                fd = np.array([(values(x + d) - values(x - d)) / (2*h) for d in h*np.eye(6)])
                for i, grad in enumerate((g, c[2], step.gradient)):
                    errors[i+1] = max(errors[i+1], relative(fd[:, i], grad))
        print("Max kernel absolute error and relative J, Φ, loss gradient errors", errors)
        self.assertLess(errors[0], 1e-12)
        self.assertLess(errors[1:].max(), 1e-7)

    def test_physical_bounds_and_equilibrium(self):
        target = next(inverse.targets(513, 1))
        for n, radial in benchmark.ARMS.values():
            for step in inverse.optimize(target, n, radial, self.native):
                bars = lattice.members(step.exact())
                self.assertEqual(sum(b.pinned for b in bars), 6)
                self.assertEqual(len(bars), 14)
                self.assertTrue(all(b.stiffness > 0 and b.rest_ratio > 0 for b in bars))
                for i in range(3):
                    force = sum(b.offset[i] * b.stiffness * (1-b.rest_ratio) for b in bars)
                    self.assertEqual(force, 0)
        # Positive stiffness matrices alone cannot authorize a zero rest length.
        x = (Q(1),)*3 + (Q(-1, 4),)*3
        self.assertTrue(lattice.inertia(x, 4).is_pos_def)
        self.assertFalse(lattice.release(x))

    def test_quarter_leak_and_singular_boundary(self):
        x = (Q(1),)*3 + (Q(7, 16),)*3
        k = lattice.blocks(x, 4)[lattice.sectors(4).index((1, 1, 1))]
        self.assertEqual(quad_form(k, (Q(1), Q(-1), Q(0))), Q(-1, 8))
        self.assertTrue(lattice.inertia(x, 2).is_pos_def)
        self.assertFalse(lattice.release(x))
        for kernel in (inverse.python_kernel, self.native):
            kernel(np.array(x, dtype=float), 2)
            with self.assertRaises(np.linalg.LinAlgError):
                kernel(np.array(x, dtype=float), 4)
        boundary = (Q(5, 4),)*3 + (Q(1, 2),)*3
        self.assertEqual(lattice.inertia(boundary, 4), Inertia(188, 0, 4))
        self.assertFalse(lattice.release(boundary))
        for raw, signs in [([[0, 1, 2], [1, 0, -3], [2, -3, 0]], Inertia(2, 1, 0)),
                           ([[0, 1, 0], [1, 0, 0], [0, 0, 1]], Inertia(2, 1, 0)),
                           ([[0, 0], [0, 0]], Inertia(0, 0, 2))]:
            self.assertEqual(lattice._inertia([list(map(Q, r)) for r in raw]), signs)

    def test_reject_bad_data(self):
        x = inverse.START
        for kernel in (inverse.python_kernel, self.native):
            for bad in ([1]*5, [1, 1, 0, 0, 0, 0], [np.inf]*6, [np.nan]*6, [1j]*6):
                with self.assertRaises(ValueError):
                    kernel(bad, 2)
            for n in (True, 0, 3, 4.0, 8):
                with self.assertRaises(ValueError):
                    kernel(x, n)
            for other in (np.repeat(x, 2)[::2], x[::-1].copy()[::-1],
                          x.astype(">f8"), x.astype(np.longdouble)):
                np.testing.assert_array_equal(kernel(other, 4)[0], kernel(x, 4)[0])
        for bad in (x, (Q(1),)*5, (Q(0),)*6, (Q(1),)*5+(True,)):
            with self.assertRaises(ValueError):
                lattice.release(bad)
        for field in (-np.eye(3), np.ones((3, 3)), np.eye(4), np.full((3, 3), np.nan)):
            with self.assertRaises(ValueError):
                inverse.Target(field, np.eye(3), np.eye(3))

    def test_paired_ablation_and_rotations(self):
        cases = list(inverse.targets(5117, 10))
        paths = benchmark.run(cases, self.native)
        repeat = benchmark.run(list(inverse.targets(5117, 10)), self.native)
        for name, group in paths.items():
            n, radial = benchmark.ARMS[name]
            for t, path, replay in zip(cases, group, repeat[name], strict=True):
                self.assertEqual(len(path), len(replay))
                np.testing.assert_array_equal(path[0].theta, inverse.START)
                for step, other in zip(path, replay):
                    np.testing.assert_array_equal(step.theta, other.theta)
                self.assertLessEqual(np.max(np.abs(path[-1].gradient)), inverse.TOL)
                self.assertLessEqual(len(path)-1, inverse.BUDGET)
                self.assertTrue(all(b.loss <= a.loss for a, b in zip(path, path[1:])))
                reference = inverse.optimize(t, n, radial)[-1]
                self.assertLess(np.max(np.abs(path[-1].theta - reference.theta)), 1e-8)
            stats = benchmark.screen(group, n)
            self.assertEqual(stats["four_fail"], {1: 7, 2: 5, 4: 0}[n])
            self.assertEqual(stats["parity_fail"], int(n == 1))
        audit = benchmark.rotation_audit(cases[:1], {k: v[:1] for k, v in paths.items()}, self.native)
        for n in (1, 4):
            self.assertGreater(audit[f"cartesian_{n}"]["theta"], 1e-6)
            self.assertLess(audit[f"gram_{n}"]["theta"], 1e-11)

    def test_design_fails_closed(self):
        target = next(inverse.targets(421, 1))
        self.assertTrue(lattice.release(inverse.design(target, self.native)))
        with patch.object(inverse, "release", return_value=False):
            with self.assertRaisesRegex(ArithmeticError, "release"):
                inverse.design(target, self.native)
        with patch.object(inverse, "BUDGET", 0):
            with self.assertRaisesRegex(ArithmeticError, "budget"):
                inverse.design(target, self.native)
        study = ROOT / "studies/lattice"
        raw = subprocess.check_output([sys.executable, "-I", "-B", str(study / "design.py"),
                                       str(study / "target.json")])
        result = json.loads(raw)
        self.assertTrue(lattice.release(tuple(map(Q, result["a"] + result["t"]))))


if __name__ == "__main__":
    unittest.main()
