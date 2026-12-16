from collections import Counter
from itertools import combinations, permutations
from unittest import TestCase

from alignment import comparison
from census import ends
from hidden import aggregate, frequencies, order_flags, patterns


class Hidden(TestCase):
    def test_rank_patterns_agree_with_full_subsets(self):
        for n in range(11):
            sequence = "abcdefghij"[:n]
            for k in range(n + 1):
                directly = Counter()
                for letters in combinations(sequence, k):
                    projected = tuple(letters.index(c) for c in ends(sequence) if c in letters)
                    directly[projected] += 1
                self.assertEqual(patterns(n, k), directly)
        with self.assertRaises(ValueError):
            patterns(3, 4)

    def test_outer_orders_are_uniform_but_they_are_dependent(self):
        for ranks in patterns(11, 4):
            result = frequencies(ranks)
            for d in range(7):
                self.assertEqual(result["full", d], result["restricted", d])
                either = sum(result["either", j] for j in range(d + 1))
                both = sum(result["both", j] for j in range(d + 1))
                self.assertEqual(either + both, 2 * sum(result["full", j] for j in range(d + 1)))
            self.assertEqual(result["both", 0], int(ranks == (3, 0, 2, 1)))

    def test_cumulative_mask_counts(self):
        rows = [
            (False, True, True, False, True),
            (True, True, False, False, False),
            (False, True, True, False, True),
        ]
        output = dict(aggregate(Counter(rows)))
        self.assertEqual(len(output), 32)
        for mask, count in output.items():
            allowed = {j for j, m in enumerate(mask) if m}
            matches = sum(allowed <= {i for i, x in enumerate(r) if x} for r in rows)
            self.assertEqual(count, matches)

    def test_spacing_does_not_depend_on_the_missing_labels(self):
        x = "CCABBDXDDEMZ"
        letters = "ABCDE"
        loc = dict(zip(letters, [7, 8, 26, 10, 27], strict=True))
        flags = order_flags(x, loc, set(letters))
        for new in permutations(letters):
            table = str.maketrans(letters, "".join(new))
            changed = order_flags(x.translate(table), {c.translate(table): i for c, i in loc.items()}, set(new))
            self.assertEqual(flags, changed)

    def test_all_rotations_directly(self):
        for x in ["AENz0K0M0[NAM", "AABBBBAAB", "AAAXX", "AAAAA"]:
            singleton = {23: 4, 24: 5, 28: 6, 29: 22, 30: 24}
            for letters in permutations("AENM["):
                positions = dict(zip(letters, singleton, strict=True))
                scores = []
                for r in range(len(x)):
                    exact = near = 0
                    for c, p in positions.items():
                        i = singleton[p] + r
                        exact += x[i % len(x)] == c
                        near += c in [x[(i + d) % len(x)] for d in (-1, 0, 1)]
                    scores.append((exact, near))
                best = max(e for e, _ in scores)
                close = any(e >= 4 and n == 5 for e, n in scores)
                ties = tuple(r for r, (e, _) in enumerate(scores) if e == best)
                self.assertEqual(comparison(x, positions, singleton), (best, close, ties))
