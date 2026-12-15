import math
from collections import Counter
import unittest

from src.columns.copy import Grid, histogram, permanent, relabelings, aligned
from src.columns.shared import independent, shared_count


class ColumnTest(unittest.TestCase):
    def test_distribution_matches_full_relabeling_and_best_offset(self):
        grid = Grid.of("ABC.aCA.B", "bcACAcC", width=4)
        for word in ("AAB.aB", "ABCbcd", "BCaCaD", "bAcCD", "ABC...."):
            alternatives = list(relabelings(word))
            for i in range(4):
                brute = Counter(grid.matches(w, i) for w in alternatives)
                self.assertEqual(histogram(word, grid, i), brute)
            observed = Counter(max(grid.matches(w, i) for i in range(4)) for w in alternatives)
            self.assertEqual(observed, aligned(word, grid, range(4)))

    def test_equal_rewards_do_not_overflow_the_polynomial(self):
        for m in range(7):
            table = [[2] * m for _ in range(m)]
            self.assertEqual(permanent(table), Counter({2*m: math.factorial(m)}))

    def test_excluding_all_known_signs_before_scoring_controls(self):
        grid = Grid.of("ABACA.CDEad", width=5)
        word = "ABCDEadf"
        fixed = set("ABd")
        selected = [t for t in relabelings(word)
                    if all(t[word.index(c)] == c for c in fixed)]
        expected = Counter(sum(t[i] in grid.columns[i % 5] for i, c in enumerate(word) if c not in fixed)
                           for t in selected)
        self.assertEqual(independent(word, grid, fixed), expected)
        num, den = shared_count(word, grid, fixed)
        options = {tuple(t.index(c) for c in sorted(fixed)) for t in relabelings(word)}
        good = {p for p in options if all(c in grid.columns[i % 5] for c, i in zip(sorted(fixed), p))}
        self.assertEqual((num, den), (len(good), len(options)))

    def test_matches_stop_at_source_boundary(self):
        grid = Grid.of("AB", "CD", width=2)
        self.assertEqual(grid.longest("ABCD", 0), 2)
        self.assertEqual(grid.longest("ABCD", 1), 0)
        self.assertEqual(grid.longest("XABCD", 1), 2)
