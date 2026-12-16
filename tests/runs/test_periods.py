import unittest
from itertools import combinations, product

from periods import Projection, independent
from wheels import strict


class Periods(unittest.TestCase):
    def test_every_short_projection_against_cycles(self):
        for length in range(1, 8):
            for seq in product("ABC", repeat=length):
                text = "".join(seq)
                v = Projection.read(text)
                allowed = []
                for n in range(1, 5):
                    used = "".join(sorted(set(seq)))
                    group = used + "XYZ"[: max(0, n - len(used))]
                    works = len(used) <= n and strict("", text, [group])
                    self.assertEqual(works, v.valid(n), (text, n))
                    if works:
                        allowed.append(n)
                self.assertEqual(v.possible(), bool(allowed), text)
                if v.gaps and allowed:
                    self.assertEqual(allowed, [len(set(text))], text)

    def test_nonoverlap_against_subsets(self):
        for starts in ((), (1, 31, 32, 33, 64, 65, 98, 140), (71, 5, 72, 4, 41, 11, 99)):
            count = max(
                k
                for k in range(len(starts) + 1)
                if any(
                    all(abs(i - j) >= 32 for i, j in combinations(subset, 2)) for subset in combinations(starts, k)
                )
            )
            self.assertEqual(independent(starts), count)
