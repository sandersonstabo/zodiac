from math import prod
from unittest import TestCase

from influence import shift


def batch(parts, mass, opening):
    weight = prod(parts)
    return {
        "reading": "ABCDXYZ",
        "mass": mass,
        "opening": opening,
        "weight": weight,
        "probability": weight / mass,
        **{f"step{i}": value for i, value in enumerate(parts, 1)},
    }


class ConditionedWeight(TestCase):
    def test_early_late_and_normalizer_changes(self):
        baseline = batch([0.5] * 7, 0.125, 0.25)
        alternate = batch([0.25, 0.5, 0.5, 0.5, 0.5, 1, 0.125], 0.0625, 0.375)
        start, end, raw, total, change, opening, within, site, text, step = shift(baseline, alternate)
        self.assertEqual((start, end, raw, total, change), (0.5, 0.5, 0.25, 0.5, 0.5))
        self.assertEqual(opening, 1.5)
        self.assertAlmostEqual(within, 1 / 3)
        self.assertEqual((site, text, step), (7, "CDXYZ", 0.25))

    def test_break_early_tie_at_the_first_site(self):
        baseline = batch([0.5] * 7, 0.125, 0.25)
        alternate = batch([0.25, 0.25] + [0.5] * 5, 0.125, 0.25)
        self.assertEqual(shift(baseline, alternate)[-3:], (1, "A", 0.5))

    def test_unrelated_normalizations_cannot_be_combined(self):
        baseline = batch([0.5] * 7, 0.125, 0.25)
        with self.assertRaisesRegex(ValueError, "Probability mismatch"):
            shift(baseline, {**baseline, "step5": 1})
        with self.assertRaisesRegex(ValueError, "Invalid opening"):
            shift(baseline, {**baseline, "opening": 0.01})
