import unittest

from blind import correction, validate
from holes import Source


class Blind(unittest.TestCase):
    def test_two_independent_origins(self):
        source = Source("code", "", "A" * 67 + "G" + "A" * 9, {}, {67: "Z", 1: "X"}, {})
        mask = {"x": "a" + "A" * 12, "y": "D" * 31 + "b"}
        case = {"site": "1", "before": "A", "after": "X"}
        self.assertEqual(correction(source, 2, 37, case, mask), ("X", 1, 1, 1))
        tail = case | {"site": "45", "before": "G", "after": "Z"}
        self.assertEqual(correction(source, 2, 37, tail, mask), ("Z", 1, 1, 1))
        self.assertEqual(correction(source, 2, 37, tail | {"before": "A"}, mask), ("Z", 1, 1, 0))

    def test_gaps_and_repeats(self):
        template = {
            "rank": "1",
            "x": "B",
            "y": "CA",
            "center": "-12",
            "total": "7000",
            "bound": "0",
            "site": "2",
            "before": "C",
            "after": "D",
            "same": "1200",
            "best_mass": "100",
        }
        cases = [template, template | {"rank": "2", "x": "A", "total": "4000"}]
        validate(cases, cases)
        for changed in (
            {"total": "4750"},
            {"bound": "1750"},
            {"rank": "3"},
            {"x": "B"},
            {"best_mass": "3500"},
            {"before": "X"},
        ):
            bad = [template, cases[1] | changed]
            with self.assertRaises(ArithmeticError):
                validate(bad, bad)
        with self.assertRaises(ArithmeticError):
            validate(cases, [template, cases[1] | {"x": "F"}])
