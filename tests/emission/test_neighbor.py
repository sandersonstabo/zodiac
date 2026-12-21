from unittest import TestCase

from neighbor import altered, change, normalized, ranking


class Neighbor(TestCase):
    def test_renamings_are_free_only_when_no_other_use_changes(self):
        x = "ABCAB"
        y = "DEAF"
        scores = normalized(y)
        self.assertEqual(altered(scores, [1, 2], "21"), scores)
        self.assertNotEqual(altered(normalized(x + y), [6, 7], "21"), normalized(x + y))
        self.assertEqual(altered(normalized(x + y), [5, 6], "21"), normalized(x + y))

    def test_orientation_and_noncontiguous_moves(self):
        initial = normalized("ABCDBACFE")
        self.assertEqual(altered(initial, [4, 3, 2], "231"), normalized("ABBCDACFE"))
        self.assertEqual(altered(initial, [0, 6], "21"), normalized("CBCDBAAFE"))
        for sites, order in [([1, 1], "12"), ([0, 2], "11"), ([0, 1], "123")]:
            with self.assertRaises(ValueError):
                altered(initial, sites, order)

    def test_injected_swap_and_possible_corrections_have_different_ties(self):
        rows = {
            order: {
                "log": value,
                "pattern": str(value),
                "first": value,
                "second": value,
                "rse": 0,
                "peak": 1,
                "short_log": 0,
            }
            for order, value in zip(["123", "132", "213", "231", "312", "321"], [3, 2, 5, 3, 1, 5], strict=True)
        }
        result = change(rows, "short")
        self.assertEqual((result["credit"], result["ties"]), (0.5, 2))
        self.assertEqual((result["full_credit"], result["full_rank"]), (0, 3))
        self.assertEqual(result["win"], 1)
        self.assertEqual(ranking(rows, rows, "213"), (1, 2, 0.5))
