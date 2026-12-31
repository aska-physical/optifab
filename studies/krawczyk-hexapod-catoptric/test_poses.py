"""Exact checks on the charts, the bar equations and the stiffness witnesses."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact import I, Q, krawczyk
import poses as p


class PoseTests(unittest.TestCase):
    def test_lifts_and_hinge(self):
        u = [Q(1, 2), Q(1, 3), Q(-1, 5)]
        r, _ = p.frame(0, u)
        self.assertEqual(r, p.frame(1, [x/p.dot(u, u) for x in u])[0])
        self.assertEqual(r, p.frame(1, [-x for x in u])[0])
        self.assertEqual(p.determinant(r), 1)
        self.assertEqual([[p.dot(x, y) for y in r] for x in r],
                         [list(row) for row in p.BASIS])
        half = [Q(3, 5), Q(4, 5), Q(0)]
        for chart in (0, 1):
            rotation, axes = p.frame(chart, half)
            self.assertEqual(sum(row[j] for j, row in enumerate(rotation)), -1)
            self.assertNotEqual(p.determinant(axes), 0)

    def test_derivative_by_degree_four_interpolation(self):
        # Holding all other coordinates fixed, D F is polynomial of
        # degree <= 4, where D=(1+u.u)^2. A five-point stencil is exact.
        legs = next(p.fixtures())[1]
        for chart in (0, 1):
            for u in ([Q(1, 2), Q(1, 3), Q(-1, 5)], [Q(0), Q(1), Q(0)]):
                state = u + [Q(1), Q(2), Q(3)]
                f, jac = p.system(legs, chart, state)
                d = 1 + p.dot(u, u)
                for j in range(6):
                    samples = []
                    for h in (-2, -1, 1, 2):
                        x = state.copy()
                        x[j] += h
                        scale = (1 + p.dot(x[:3], x[:3]))**2
                        values, _ = p.system(legs, chart, x)
                        samples.append([scale*y for y in values])
                    for i, ys in enumerate(zip(*samples)):
                        derivative = p.dot((1, -8, 8, -1), ys)/12
                        correction = 4*d*u[j]*f[i] if j < 3 else 0
                        self.assertEqual(derivative, d*d*jac[i][j] + correction)

    def test_circle_hypotheses(self):
        for name, legs, _, height in p.fixtures():
            if height is None:
                continue
            with self.subTest(name=name):
                p.check_circles(legs)
                with self.assertRaisesRegex(ValueError, "circle"):
                    p.check_circles([legs[1], *legs[1:]])
                with self.assertRaisesRegex(ValueError, "collinear"):
                    p.check_circles(legs[:2]*3)

    def test_double_counting_and_perturbed_actuator(self):
        h = Q(9, 5)
        legs = p.tripod([Q(-7, 10)]*3, h)
        state = [Q(0)]*3 + [h]*3
        a, (det, stiffness) = p.certify(legs, 0, state)
        b, _ = p.certify(legs, 1, state)
        self.assertLessEqual(p.separation(a, b), 0)
        self.assertGreater(det, 1)
        self.assertGreater(stiffness, Q(1, 4))
        noisy = p.tripod([Q(-7, 10)]*3, h, noise=True)
        with self.assertRaises(ValueError):
            krawczyk(lambda x: p.system(noisy, 0, x), state, p.RADIUS)
        with self.assertRaises(ValueError):
            p.check(legs, 16, h, "0 0 0 0 1.8 1.8 1.8\n")

    def test_rank_drop_and_stiffness_refusal(self):
        self.assertEqual(p.singular_control(), 5)
        singular = p.tripod([Q(4, 5), Q(-2, 5), Q(-2, 5)], Q(3))
        state = [Q(0)]*3 + [Q(3)]*3
        with self.assertRaisesRegex(ValueError, "singular"):
            krawczyk(lambda x: p.system(singular, 0, x), state, p.RADIUS)
        identity = [[Q(int(i == j)) for i in range(6)] for j in range(6)]
        with self.assertRaisesRegex(ValueError, "stiffness"):
            p.stiffness(singular, identity, [[I(-1, 1)]*6]*6)


if __name__ == "__main__":
    unittest.main()
