import unittest
from collections import Counter
from itertools import pairwise, permutations
from pathlib import Path

from catalog import variants
from profiles import collect, key_counts, vectors
from wheels import readings


class Profiles(unittest.TestCase):
    def test_multiplicities_by_label(self):
        for sizes in ((1, 1, 2, 2, 4), (3, 2, 1, 3, 1, 4), (1, 2, 2)):
            for need in (
                ((1, True), (2, False)),
                ((2, False), (1, True), (1, False)),
                ((2, True), (2, True), (3, True)),
            ):
                reference = Counter(
                    seq
                    for seq in permutations(sizes, len(need))
                    if all(s >= n and (f or s == n) for s, (n, f) in zip(seq, need, strict=True))
                )
                self.assertEqual(reference, dict(vectors(need, Counter(sizes))))

    def test_all_witnesses(self):
        data = Path("data")
        _, x, y = next(variants(data / "raw"))
        expected = {
            name: Counter(key_counts(data / "solutions" / (name + "-key.tsv")).values())
            for name in ("z408", "z340")
        }
        for label, i, j, n, shape, profile, sizes, _, groups, orders in collect(data):
            if sizes:
                self.assertEqual(expected[profile], Counter(map(len, orders)))
                self.assertEqual(sizes, tuple(map(len, orders[: len(groups)])))
            clean = tuple(o.replace(".", "") for o in orders if o.strip("."))
            left, right = readings(x, y, clean)
            self.assertEqual(left, shape)
            self.assertEqual(left[i - 1 : i + n - 1], right[j - 1 : j + n - 1])
            successor = {a: b for o in orders for a, b in pairwise(o + o[0]) if a != "."}
            short = [x] if label != "five" else [x[:k] + "M" + x[k:] for k in (5, 6)]
            for text in [*short, y]:
                for order in clean:
                    seen = [s for s in text if s in order]
                    self.assertTrue(all(successor[a] == b for a, b in pairwise(seen)))
