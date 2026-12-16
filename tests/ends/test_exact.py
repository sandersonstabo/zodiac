from itertools import combinations
from unittest import TestCase

from census import ends, first
from chain import inversions
from exact import exchange, score


class Exact(TestCase):
    def test_exchanging_a_pair_changes_only_the_two_positions(self):
        for text in ["XYY", "ABCDEFGHIJKLMNOPQRSTUVWXYZ"]:
            for a, b in combinations(range(len(text)), 2):
                other = exchange(text, a, b)
                self.assertEqual(exchange(other, a, b), text)
                self.assertEqual(
                    [i for i, (x, y) in enumerate(zip(text, other, strict=True)) if x != y],
                    [a, b] if text[a] != text[b] else [],
                )
        for a, b in [(-1, 0), (3, 4), (1, 1), (4, 3)]:
            with self.assertRaises(ValueError):
                exchange("abcd", a, b)

    def test_all_rotations_against_the_changed_singleton_rows(self):
        x = "AENz0K0M0[NAM"
        y = "C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9"
        earlier = "HENFLPQKMzYA"
        for a, b in combinations(range(len(y)), 2):
            changed = exchange(y, a, b)
            singleton = "".join(c for c in changed if changed.count(c) == 1)
            totals = [sum(x[(i + k) % 13] == c for i, c in enumerate(singleton)) for k in range(13)]
            shared = "".join(c for c in first(changed) if c in x)
            full = "".join(c for c in ends(first(x)) if c in changed)
            restricted = ends("".join(c for c in first(x) if c in changed))
            given = "".join(c for c in first(x) if c in earlier)
            want = "".join(c for c in ends(earlier) if c in x)
            actual = score(x, changed, earlier)
            rotations = ",".join(str(i) for i, v in enumerate(totals) if v == max(totals))
            self.assertEqual(
                actual,
                (max(totals), int(full == shared), int(restricted == shared), inversions(given, want), rotations),
            )
