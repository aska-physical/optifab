"""Exact dispatch regression, differential, boundary and code mutation checks."""

import inspect
import random
import subprocess
import sys
import unittest
from dataclasses import replace
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
STUDY = ROOT / "studies" / "campus-dispatch"
sys.path[:0] = [str(ROOT), str(STUDY), str(ROOT / "tests")]

import day
import dispatch_oracle
from optifab import dispatch
from optifab.dispatch import Optimum, Problem, Refusal, Site, Slot, check, solve


def brute(p, step):
    def matrix(field):
        return [[getattr(s, field) for s in site.slots] for site in p.sites]

    return dispatch_oracle.grid(p.demand, matrix("low"), matrix("high"), matrix("free"),
                                matrix("slope"), [site.budget for site in p.sites], step)


def site(budget, *rows):
    return Site(Q(budget), tuple(Slot(*map(Q, row)) for row in rows))


class TestReferenceDay(unittest.TestCase):
    def test_floor_and_shutdown_boundary(self):
        for i in range(144, 465):
            t = Q(i, 8)
            self.assertEqual(day.floor_mw(t), dispatch_oracle.floor_mw(t))
        self.assertEqual(day.floor_mw(Q(30)), Q(2658833, 4712500))
        self.assertEqual(day.floor_mw(Q(38)), Q(18611831, 6637500))
        self.assertIsNone(day.floor_mw(Q(41)))
        with self.assertRaises(ValueError):
            day.floor_mw(30.0)

    def test_daily_grid_and_snapshot(self):
        p = day.scenario()
        plan = solve(p)
        self.assertEqual(sum(p.demand), 247)
        self.assertEqual(plan.cost, Q(1810, 7))
        self.assertEqual(brute(p, Q(1, 4)), plan.cost)
        self.assertEqual(plan.tolls, (Q(1, 42), Q(0)))
        self.assertEqual(day.render(), (STUDY / "day.json").read_text(encoding="utf-8"))
        self.assertEqual(day.witness()["utility_MWh"], Q(1210424, 4375))

    def test_peak_window_is_sharp(self):
        self.assertIsInstance(solve(day.peak(Q(18))), Optimum)
        for excess in (Q(1, 2**180), Q(1, 4), Q(1)):
            r = solve(day.peak(18 + excess))
            self.assertEqual(r, Refusal("cut", (14, 15, 16), excess))
        self.assertIsNone(brute(day.peak(Q(19)), Q(1, 4)))

    def test_relaxed_optimum_breaks_physical_floor(self):
        p = day.scenario()
        relaxed = solve(day.scenario(relax_floors=True))
        self.assertLess(relaxed.cost, solve(p).cost)
        self.assertLess(relaxed.load[1][0], day.floor_mw(Q(38)))
        with self.assertRaisesRegex(ValueError, "operating envelope"):
            check(p, relaxed)
        self.assertLess(solve(day.scenario(exact_floors=True)).cost, solve(p).cost)

    def test_uniform_loop_cop_is_degenerate(self):
        uniform = day.scenario(uniform=True)
        plan = solve(uniform)
        # Transfer 1/4 MWh to the warm site in hour 0 without drawing storage.
        cool, warm = plan.load
        shifted = ((cool[0] - Q(1, 4), *cool[1:]), (warm[0] + Q(1, 4), *warm[1:]))
        self.assertEqual(plan.cost, sum(uniform.demand) * Q(29, 28))
        check(uniform, replace(plan, load=shifted))
        other = solve(day.scenario())
        with self.assertRaisesRegex(ValueError, "duality gap"):
            check(day.scenario(), replace(other, load=shifted, cost=other.cost + Q(1, 168)))

    def test_replay_fixed_margins_and_whole_wh(self):
        p = day.scenario()
        r = solve(p)
        with self.assertRaises(ValueError):
            day.gate_replay(p, replace(r, load=r.load[:1]))
        lines = day.gate_replay(p, r)
        self.assertEqual([y for _, y in lines], ["ok 1000000", "ok 0", "ok 2000000", "ok 1000000"])
        exe = ROOT / "formal" / ".lake" / "build" / "bin" / "plantgate"
        if exe.is_file():
            payload = "".join(x + "\n" for x, _ in lines)
            run = subprocess.run([str(exe)], input=payload, text=True, capture_output=True, check=True)
            self.assertEqual(run.stdout.splitlines(), [y for _, y in lines])


class TestDispatch(unittest.TestCase):
    def test_grid_differential(self):
        # All capacity data are multiples of the grid unit. Slopes need not be.
        rng = random.Random(113581)
        outcomes = set()
        for case in range(600):
            m, n = rng.randint(1, 3), rng.randint(1, 4)
            step = Q(1, rng.choice((1, 3, 8, 97)))
            sites = []
            for _ in range(m):
                rows = tuple(Slot(step * rng.randint(0, 1), step * rng.randint(2, 4),
                                  step * rng.randint(-1, 5), Q(rng.randint(0, 7), rng.randint(1, 9)))
                             for _ in range(n))
                sites.append(Site(step * rng.randint(0, 9), rows))
            p = Problem(tuple(step * rng.randint(0, 4*m) for _ in range(n)), tuple(sites))
            result = solve(p)
            check(p, result)
            expected = brute(p, step)
            outcomes.add(getattr(result, "reason", "optimum"))
            self.assertEqual(getattr(result, "cost", None), expected, (case, p))
        self.assertEqual(outcomes, {"floor", "store", "cut", "optimum"})

    def test_reroute_scarce_storage(self):
        # Filling hour zero at the cheaper site first blocks hour one unless
        # the solver can cancel the earlier allocation through a reverse arc.
        p = Problem((Q(1), Q(1)), (site(1, (0, 1, 0, 1), (0, 1, 0, 1)),
                                   site(0, (0, 1, 1, 2), (0, 1, 1, 9))))
        r = solve(p)
        self.assertEqual(r.load, ((0, 1), (1, 0)))
        self.assertEqual(r.cost, 3)
        self.assertEqual(brute(p, Q(1)), r.cost)

    def test_all_singletons_and_whole_day_pass_but_subset_fails(self):
        # Hours 0 and 2 each need the same last MWh. Hour 1 has stranded cooling.
        p = Problem((Q(1), Q(0), Q(1)), (site(1, (0, 1, 0, 1), (0, 5, 5, 1), (0, 1, 0, 1)),))
        self.assertIsNone(brute(p, Q(1)))
        r = solve(p)
        self.assertEqual(r, Refusal("cut", (0, 2), Q(1)))
        for idx in [(0,), (2,), (0, 1, 2), (0, 2, 2), (False, 2), (-1, 2), (0, 3), ()]:
            with self.assertRaises(ValueError):
                check(p, replace(r, indices=idx))
        with self.assertRaises(ValueError):
            check(p, replace(r, deficit=Q(2)))

    def test_exact_boundary_with_negative_net_cooling(self):
        # Zero cooling, 0.2 MWh fixed heat and 1 MWh IT even at the floor.
        eps = Q(1, 2**180)
        s = site(Q(6, 5), (1, 2, Q(-1, 5), 1))
        p = Problem((Q(1),), (s,))
        self.assertEqual(solve(p).cost, 1)
        for altered, reason in [(replace(p, demand=(1 - eps,)), "floor"),
                                (replace(p, demand=(1 + eps,)), "cut"),
                                (replace(p, sites=(replace(s, budget=s.budget - eps),)), "store")]:
            r = solve(altered)
            self.assertEqual(r, Refusal(reason, (0,), eps))
            with self.assertRaises(ValueError):
                check(p, r)

    def test_no_solver_in_checker(self):
        p = day.scenario()
        r = solve(p)
        with patch.object(dispatch, "_route", side_effect=RuntimeError):
            check(p, r)
            with self.assertRaises(ValueError):
                check(p, replace(r, tolls=(Q(0), Q(0))))

    def test_shapes_and_malformed_numbers(self):
        p = Problem((Q(1),), (site(0, (0, 1, 1, 1)),))
        r = solve(p)
        s = p.sites[0]
        for bad in (True, 1, 1.0, float("nan"), float("inf"), "1", Q(-1)):
            with self.assertRaises(ValueError):
                solve(replace(p, demand=(bad,)))
            with self.assertRaises(ValueError):
                solve(replace(p, sites=(replace(s, budget=bad),)))
            with self.assertRaises(ValueError):
                check(p, replace(r, prices=(bad,)))
        for bad in [Problem((), (s,)), Problem(p.demand, ()), Problem([Q(1)], (s,)),
                    Problem(p.demand, (site(0),)), Problem(p.demand, (site(0, (2, 1, 1, 2)),)),
                    Problem(p.demand, (site(0, (0, 1, 1, -1)),))]:
            with self.assertRaises(ValueError):
                solve(bad)
        for bad in [replace(r, load=()), replace(r, load=((Q(1), Q(0)),)), replace(r, tolls=()),
                    replace(r, prices=(Q(1), Q(1))), replace(r, cost=True), replace(r, tolls=(Q(-1),)),
                    replace(r, load=((1.0,),)), Refusal("cut", (0,), True)]:
            with self.assertRaises(ValueError):
                check(p, bad)

    def test_checker_code_mutants(self):
        # Each forged witness must fail the real checker and pass exactly the
        # version with the target check weakened. Execute only local test code.
        z, o, two = Q(0), Q(1), Q(2)
        unit = site(0, (0, 1, 1, 0))
        missing = Optimum(((z,),), z, (z,), (z,))
        cases = [
            ("tuple(total) == p.demand", "True", Problem((o,), (unit,)), missing),
            ("s.low <= x <= s.high", "x <= s.high",
             Problem((z,), (site(0, (1, 1, 1, 0)),)), missing),
            ("draw += max", "draw = max",
             Problem((o, o), (site(1, (0, 1, 0, 0), (0, 1, 0, 0)),)),
             Optimum(((o, o),), z, (z, z), (z,))),
            ("cost == result.cost == bound", "cost == result.cost",
             Problem((o,), (site(0, (0, 1, 1, 1)), site(0, (0, 1, 1, 2)))),
             Optimum(((z,), (o,)), two, (o,), (z, z))),
            ("(s.low, knee, s.high)", "(s.low, s.high)",
             Problem((two,), (site(1, (0, 2, 1, 0)),)),
             Optimum(((two,),), z, (o,), (two,))),
            ("cost == result.cost == bound", "cost == bound",
             Problem((z,), (unit,)), replace(missing, cost=o)),
        ]
        source = inspect.getsource(check)
        for old, new, problem, forged in cases:
            with self.subTest(old=old, new=new):
                self.assertEqual(source.count(old), 1)
                with self.assertRaises(ValueError):
                    check(problem, forged)
                namespace = vars(dispatch).copy()
                exec(compile(source.replace(old, new), "<checker mutant>", "exec"), namespace)
                namespace["check"](problem, forged)


if __name__ == "__main__":
    unittest.main()
