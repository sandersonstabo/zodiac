import unittest

from placements import minimal
from unlink import subsets


class Exclusions(unittest.TestCase):
    def test_all_minimal_causes_including_a_pair(self):
        records = [
            (
                0,
                mode,
                1,
                "unit",
                "RADIANS",
                16,
                "unit",
                "INCHES",
                "units",
                256 >> len(mode.replace("-", "")),
                "",
                "",
            )
            for mode in ("Y", *(s or "-" for s in subsets if "C" not in s and not {"P", "W"} <= set(s)))
        ]
        self.assertEqual(next(minimal(records))[-2:], (6, "C,PW"))
        self.assertEqual(next(minimal(records[:1]))[-2:], (0, "X"))

    def test_stronger_requirement_cannot_raise_count(self):
        rows = [
            (1, mode, 3, "unit", "RADIANS", 12, "unit", "INCHES", "units", n, "", "")
            for mode, n in (("Y", 1), ("-", 10), ("C", 8), ("L", 7), ("CL", 8))
        ]
        with self.assertRaises(ArithmeticError):
            list(minimal(rows))
