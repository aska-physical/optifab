"""Exact controls, independent reflection identities and complete C replay."""

import ast
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import defocus
from exact import I, SingularMatrix, determinant, inverse, krawczyk
import fold
import optics
import study


class IntervalTests(unittest.TestCase):
    def test_exact_sources(self):
        for name in ("exact", "poses", "fold", "optics", "defocus"):
            tree = ast.parse((HERE / (name+".py")).read_text(encoding="utf8"))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert)
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float)
                if isinstance(node, ast.Name):
                    self.assertNotEqual(node.id, "float")

    def test_arithmetic(self):
        a, b = I(-2, 5), I(-7, -3)
        self.assertEqual(a*b, I(-35, 14))
        self.assertEqual(3/b, I(-1, Q(-3, 7)))
        self.assertEqual(2-a, I(-3, 4))
        for p in (I(-1, 0), I(0), I(-1, 2)):
            with self.assertRaises(ValueError):
                p.reciprocal()
        with self.assertRaises(TypeError):
            I(0.0)
        with self.assertRaises(ValueError):
            I(1, -1)
        self.assertEqual(determinant([[0, 1], [2, 3]]), -2)
        self.assertEqual(inverse([[0, 1], [2, 3]]), [[Q(-3, 2), Q(1, 2)], [1, 0]])

    def test_strict_inclusion(self):
        def square(x):
            return [x[0]*x[0]-2], [[2*x[0]]]

        box = krawczyk(square, [Q(7, 5)], Q(1, 10))[0]
        self.assertLess(box.lo**2, 2)
        self.assertGreater(box.hi**2, 2)
        with self.assertRaises(SingularMatrix):
            krawczyk(square, [0], 1)
        with self.assertRaisesRegex(ValueError, "inclusion"):
            krawczyk(square, [Q(7, 5)], Q(1, 1000))
        with self.assertRaisesRegex(ValueError, "inclusion"):
            krawczyk(lambda x: (x, [[1]]), [1], 1)  # root exactly on the face
        with self.assertRaisesRegex(ValueError, "inclusion"):
            krawczyk(lambda x: ([x[0]*x[0]-1], [[2*x[0]]]), [1], 3)


class ReflectionTests(unittest.TestCase):
    def test_defocused_polynomials_from_vector_law(self):
        x, y, u, v = Q(3, 7), Q(-1, 5), Q(2, 9), Q(5, 14)
        pts, ns = optics.geometry([x, y, u, v], defocus.T, defocus.H, defocus.S)
        d = 1+u*u+v*v
        for j, normal in enumerate(ns):
            a = optics.sub(pts[j+1], pts[j])
            b = optics.sub(pts[j+2], pts[j+1])
            scale = 2*optics.dot(a, normal)/optics.dot(normal, normal)
            ray = [z-scale*n for z, n in zip(a, normal)]
            factor = d*d if j else d*(1+(x*x+y*y)/4)
            for i in (0, 1):
                self.assertEqual(factor*(b[i]*ray[2]-b[2]*ray[i]),
                                 defocus.equations(x, y, u, v)[2*j+i])

    def test_fold_and_wrong_sign(self):
        result = fold.check()
        self.assertEqual(result["hessian_rank"], 3)
        self.assertEqual(result["f_uu"], "-60/13")
        self.assertEqual(result["f_t"], "-476/625")
        # A ray incident from behind cannot be recovered by reversing its direction.
        back = [I(Q(-1, 40)), I(0), I(-77), I(0)]
        self.assertLess(optics.incidence(back, optics.T0, optics.H, Q(1))[2].hi, 0)
        self.assertFalse(optics.physical(back, optics.T0, optics.H, Q(1)))

    def test_reject_mutated_candidates(self):
        with TemporaryDirectory() as directory:
            binary = study.build(directory, "rays", False)
            t, h = next(optics.targets())
            lines = subprocess.check_output([binary], text=True,
                                            input=optics.stream([(t, h)])).splitlines()
            centers = {k: optics.read_row(line, k) for k, line in zip(optics.BRANCHES, lines)}
            boxes = optics.certify(t, h, centers)
            self.assertEqual(optics.classify(centers["twin"], Q(0), boxes), "twin")
            centers["chief"] = centers["twin"]
            with self.assertRaisesRegex(ValueError, "branch"):
                optics.certify(t, h, centers)
            with self.assertRaises(ValueError):
                optics.benchmark("\n".join(lines[:-1]), [(t, h)])
            for data in ("nan 0\n", "0.5\n", "0 inf\n"):
                self.assertNotEqual(subprocess.run([binary], text=True, input=data).returncode, 0)


class ReplayTests(unittest.TestCase):
    def test_full_run(self):
        self.assertEqual(len(set(optics.targets())), 1040)
        result = study.run(boxes=True)
        mounts = result["hexapods"]
        for name, count, flipped in (("balanced", 16, 12), ("noisy", 16, 12),
                                     ("near", 16, 4), ("dietmaier", 40, 18),
                                     ("dietmaier_noisy", 40, 19)):
            row = mounts[name]
            self.assertEqual(len(row["boxes"]), count)
            self.assertEqual(row["flipped"], flipped)
            for key in ("separation_ge", "det_K_ge", "lambda_min_ge"):
                self.assertGreater(Q(row[key]), 0)
        self.assertLess(Q(mounts["near"]["nominal_lambda_min_le"]),
                        Q(mounts["balanced"]["nominal_lambda_min_ge"])/10**5)
        self.assertEqual(result["defocused"]["variation_bounds"], [1, 1, 1])
        beam = result["focused"]
        self.assertEqual((beam["physical"], beam["backside"]), (3120, 1040))
        self.assertGreater(beam["min_u_gap_floor_1e-12"], 100000)
        self.assertEqual(beam["fixed_start"]["newton"][0], ["chief", "twin"])
        self.assertEqual(beam["fixed_start"]["lm"][1], ["chief", "twin"])
        self.assertEqual(beam["fixed_start"]["newton"][2], ["twin", "ghost"])
        for method, counts in beam["single_start"].items():
            self.assertEqual(sum(counts.values()), 1040)
            self.assertEqual(sum(beam["nearest_two_decades"][method].values()), 208)
            for label in ("chief", "twin", "ghost", "miss"):
                self.assertGreater(counts[label], 0)


if __name__ == "__main__":
    unittest.main()
