from itertools import combinations
from random import Random
from unittest import TestCase

from src.fills.trials import phrases
from src.fills.analysis import assess


class TrialTests(TestCase):
    def test_phrases_preserve_token_cuts_and_repeats(self):
        rng = Random(211)
        for _ in range(100):
            tokens = rng.choices((b"A", b"ABC", b"E", b"B" * 17, b"BA", b"XY"), k=25)
            width = rng.randrange(1, 16)
            direct = [(i+1, b"".join(tokens[i:j]).decode())
                      for i, j in combinations(range(len(tokens)+1), 2)
                      if len(b"".join(tokens[i:j])) == width]
            self.assertEqual(list(phrases(tokens, width)), direct)

    def test_distinct_fills_have_one_vote(self):
        rows = [{"fill": k, "probability": p} for k, p in (("BI", .05), ("IR", .3), ("ZZ", .65))]
        cost = {"BI": 3, "IR": 4, "ZZ": 5}
        result = assess(rows, cost)
        self.assertEqual(result[:5], (.05, .35, "BI", "IR", "ZZ"))
        with self.assertRaises(ValueError):
            assess(rows + rows[:1], cost)
