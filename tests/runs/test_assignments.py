import csv
import unittest
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

from assignments import Layout, category, choices, skeletons, traverse
from catalog import variants
from profiles import key_counts
from wheels import strict


class AssignmentTests(unittest.TestCase):
    def test_missing_sizes_and_multiplicities(self):
        a = Counter("AAABBBCCCDEEFFGGHIJJKKLLM")
        b = Counter("AABBCCCDDEFFGHHIIJKMM")
        c = choices(a, b)
        for amounts in ((2, 2, 1), (1, 1, 1, 1)):

            def sig(seq):
                return tuple(category(a[s], b[s]) for s in seq)

            ordinary = Counter(
                sig(seq)
                for seq in permutations(sorted(set(a) & set(b)), len(amounts))
                if all(min(a[s], b[s]) >= d for s, d in zip(seq, amounts, strict=True))
            )
            groups = Counter()
            for text, weight in skeletons(c, amounts):
                groups[sig(text)] += weight
            self.assertEqual(groups, ordinary)

    def test_competing_completions(self):
        for word in ("AXBAB", "ABXAB", "ABXBA", "AXBYAB", "ABXAYB", "ABXYBA", "AXYBAB", "ABXYAB", "ABZXYZAB"):
            free = "".join(sorted(set(word) - set("AB")))
            for a, b in product((1, 2, 3), repeat=2):
                partitions = [
                    (set(x), set(y))
                    for x in combinations(free, a - 1)
                    for y in combinations(free, b - 1)
                    if set(x).isdisjoint(y) and strict("", word, ["A" + "".join(x), "B" + "".join(y)])
                ]
                actual = traverse(word, free, (("A", a), ("B", b)))
                if partitions:
                    self.assertIn(tuple(map(set, actual)), partitions)
                else:
                    self.assertIsNone(actual)

    def test_count_against_position_rule(self):
        _, x, y = next(variants(Path("data/raw")))
        keys = [key_counts(Path(f"data/solutions/z{code}-key.tsv")) for code in (408, 340)]
        seen = set()
        with Path("research/results/runs/assignments.tsv").open() as stream:
            for r in csv.DictReader(stream, delimiter="\t"):
                p = r["pattern"]
                u = 9 if r["pad"] == "1" else 4
                v = u - p.count("1")
                if p[0] not in "34":
                    o = n = 0
                else:
                    long = set("34")
                    o = v + 3 - sum(p[i] in long for i in (0, 2, 4, 5, 1, 3))
                    n = v + 3 - sum(p[i] in long for i in (0, 2, 4, 5))
                self.assertEqual(int(r["options_O"]), o)
                self.assertEqual(int(r["shared_C9"]), o)
                self.assertEqual(int(r["pairs"]), o * n)
                tag = r["pad"], r["length"], o, n
                if o and tag not in seen:
                    seen.add(tag)
                    reading = r["X"] + r["Y"]
                    key = dict(zip(x + y, reading, strict=True))
                    self.assertEqual("".join(map(key.get, x + y)), reading)
                    profiles = [k | Counter({chr(i + 65): int(r["pad"]) for i in range(26)}) for k in keys]
                    layout = Layout(x, y, int(r["length"]))
                    self.assertTrue(layout.verify(key, *profiles))
                    bad = key | {"9": key["O"]}
                    self.assertFalse(layout.verify(bad, *profiles))
        self.assertTrue(seen)
