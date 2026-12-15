from collections import Counter
from itertools import product, permutations
import unittest

from src.columns.copy import Grid
from src.columns.tail import at_least_one, candidates, disagreements, independent, keyed, reassign


class TailTest(unittest.TestCase):
    def test_intersecting_runs_against_weighted_enumeration(self):
        body = "AabcAAbcabbc"
        key = keyed(body, body.upper())
        text = "AABCA"
        grid = Grid.of(body, width=3)
        pools = ["AAa", "Aa", "bbB", "CCc", "aaA"]
        bags = [Counter(x) for x in pools]
        all_rows = ["".join(s) for s in product(*pools)]
        expected = Counter(grid.matches(s, len(body)) for s in all_rows)
        self.assertEqual(independent(grid, len(body), bags, {}), expected)
        for aligned in (True, False):
            runs = candidates(body, key, text, 2, 3, aligned)
            brute = Counter()
            for s in all_rows:
                match = any(s[i:i+2] == body[j:j+2] and
                            (not aligned or (j - i - len(body)) % 3 == 0)
                            for i in range(len(text)-1) for j in range(len(body)-1))
                if match:
                    brute[grid.matches(s, len(body))] += 1
            self.assertEqual(at_least_one(grid, len(body), bags, runs), brute)

    def test_distinct_assignments_and_sign_frequencies(self):
        text, signs = "AABBA", "12??2"
        truth = {p for p in permutations(signs) if all((s == "?") == (c == "B")
                                                       for c, s in zip(text, p))}
        self.assertCountEqual(list(reassign(signs, text)), ["".join(v) for v in truth])
        with self.assertRaises(ValueError):
            keyed("11", "AB")

    def test_disagreements_are_minimal_for_each_sign(self):
        word = "ABBBABCA"
        signs = "xyyxzzyx"
        best = min(sum(l != k["xyz".index(c)] for l, c in zip(word, signs))
                   for k in product("ABC", repeat=3))
        self.assertEqual(best, disagreements(signs, word))
