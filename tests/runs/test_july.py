import math
import random
import unittest
from collections import Counter
from itertools import permutations

from july import Windows, count, matches


class ProbabilityTests(unittest.TestCase):
    def test_labeled_sampling_with_repeated_groups(self):
        for s in ("AAABBBCC", "AAAAABBC", "AAAAAABB", "AAAABBBB", "AAAAABCC"):
            favorable = sum(matches(s, p) for p in permutations(range(len(s))))
            self.assertEqual(count(tuple(Counter(s).values()), 1), favorable)
            self.assertLessEqual(favorable, math.factorial(len(s)))

    def test_random_placements_share_spaces_but_skip_document_boundaries(self):
        text = "ANONMANYAVASEANDJARONMANYASCREEN"
        data = Windows([("z408", text + "AB"), ("z340", text[3:]), ("mikado", text * 2)])
        rng = random.Random(413780)
        self.assertEqual(len(data.windows), 36)
        for _ in range(160):
            p = rng.sample(range(32), 13)
            actual = data.locate(p)
            direct = sum(matches(s, p) << i for i, s in enumerate(data.windows))
            self.assertEqual(actual, direct)
        self.assertEqual(data.masks["author"] & data.masks["play"], 0)
        self.assertEqual(data.locate((0, 8, 25, 1, 31, 5, 13, 7, 9, 26, 27, 28, 29)).bit_count(), len(data.hits))


if __name__ == "__main__":
    unittest.main()
