import unittest
from collections import Counter
from itertools import product
from pathlib import Path

from unlink import Trial, complete_count, edits, lexicon, literal

from units import changes


class Positions(unittest.TestCase):
    def test_overlapping_periods(self):
        for first, second in [("a", "a"), ("a", "b")]:
            for counts in product(range(3), repeat=4):
                stock = Counter(dict(zip("abcd", counts, strict=True)))
                for left, right in [(2, 1), (0, 2), (3, 0)]:
                    total = sum(
                        Counter(s) <= stock
                        and s[:left].count(first) == stock[first]
                        and s.count(second) == stock[second]
                        for s in product(stock, repeat=left + right)
                    )
                    self.assertEqual(
                        complete_count(stock, first, second, left, right),
                        total,
                        (stock, first, second, left, right),
                    )

    def test_four_links_against_direct_rotations(self):
        for x in literal:
            trial = Trial.load(Path("data"), 0, x)
            key = trial.known()
            self.assertEqual(trial.completions("CLPW"), self.direct(trial, key))

    def direct(self, trial, key):
        key.update({d: key[c] for d, c in zip("CLPW", "AN0K", strict=True)})
        stock = trial.stock
        left = stock - Counter(key.values())
        if Counter(key.values()) - stock:
            return 0
        total = 0
        for a in trial.closed:
            key["9"] = a
            for fill in product(left, repeat=4):
                if fill.count("O") + (a == "O") != 2:
                    continue
                key.update(zip("J|#k", fill, strict=True))
                if trial.signs.verify(key, *trial.profiles):
                    total += 1
        return total


class Interpretation(unittest.TestCase):
    def test_mask_projection_includes_boundary_swaps(self):
        words = ["A", "BA", "BC", "AC", "CAB"]
        mask = ("AB", "BC", "AC", "BC")
        cover = lexicon(words)
        found = set(edits(cover, mask))
        alternatives = set()
        for n in range(1, 6):
            for group in product(words, repeat=n):
                clean = "".join(group)
                if 3 <= len(clean) <= 5:
                    alternatives.add((clean, group))
        expected = set()
        for s in map("".join, product(*mask)):
            allowed = {t for _, _, t in changes(s)}
            expected.update((s, seq) for text, seq in alternatives if text in allowed)
        self.assertEqual(found, expected)
