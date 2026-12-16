import unittest

from spacing import mask, select


class Boundaries(unittest.TestCase):
    def test_adjacent_spans_and_duplicate_positions(self):
        spans = select("A" * 13, {0, 2, 4, 6, 9, 13})
        self.assertEqual(spans, (0, 6, 6, 13))
        self.assertEqual(mask(spans), 1 + (1 << 6) + (1 << 13))

    def test_selects_only_fully_visible_spans(self):
        self.assertEqual(select("A" * 11 + "aBC", {1, 7, 10, 12, 14}), (1, 7, 7, 10))
        self.assertEqual(select("AaaABCbb", {0, 3, 6, 8}), (3, 6))
        with self.assertRaises(ValueError):
            select("AaBB", {0, 2})

    def test_ties_use_earliest_endpoints(self):
        self.assertEqual(select("X" * 17, {0, 1, 6, 7, 13, 14, 17}), (0, 6, 6, 13))
