from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import numpy as np

from src.infill.context import accumulate, conditional, table


class ConditionalTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.docs = ["ABCADABCABB", "ZBCDA", "AABCCDA", "BB", "C", "BBZC"]
        with TemporaryDirectory() as root:
            path = Path(root)
            accumulate("build/frequencies", (s.encode() for s in cls.docs), path / "fixture.freq")
            cls.dist = table(path, "fixture")
        cls.stats = Counter(
            d[i : i + width]
            for d in cls.docs
            for width in range(1, 6)
            for i in range(len(d) + 1 - width)
        )

    def letter(self, left, c):
        p = (self.stats[c] + 0.5) / (sum(map(len, self.docs)) + 13)
        for length in range(1, 1 + min(len(left), 4)):
            key = left[-length:]
            total = sum(self.stats[key + chr(x)] for x in range(65, 91))
            p = (self.stats[key + c] + 8 * p) / (total + 8)
        return p

    def brute(self, text, position):
        left = text[:position].split(".")[-1]
        right = text[position + 1 :].split(".")[0]
        weights = []
        for index in range(65, 91):
            context = left
            mass = 1
            for c in chr(index) + right:
                mass *= self.letter(context, c)
                context += c
            weights.append(mass)
        return np.array(weights) / sum(weights)

    def test_conditioning_on_contiguous_runs_on_both_sides(self):
        masks = ["ABCAD.BCABB", ".ABCCDAAAA.", "ZBCD.ABC.DA", "BBZ.C...ABC", "CCABBCABCA."]
        at = np.array([5, 0, 4, 3, 10])
        rows = np.array([[ord(c) - 65 if c != "." else 26 for c in t] for t in masks])
        expected = np.stack([self.brute(t, i) for t, i in zip(masks, at)])
        np.testing.assert_allclose(conditional(self.dist, rows, at), expected, rtol=1e-6)
        rows[np.arange(len(masks)), at] = 5
        np.testing.assert_allclose(conditional(self.dist, rows, at), expected, rtol=1e-6)
