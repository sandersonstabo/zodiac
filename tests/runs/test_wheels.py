import itertools
import random
import unittest
from string import ascii_uppercase

from breaks import circle, complete
from wheels import (
    injective,
    measure,
    optimize,
    pack,
    partitions,
    readings,
    select,
    solution,
    strict,
)


class Wheels(unittest.TestCase):
    def test_costs_with_wraparound(self):
        r = measure("ABC", ("ABAA", "CA"))
        self.assertEqual((r.breaks, r.skips), (2, 3))

    def test_optima_include_missing_signs(self):
        rng = random.Random(130320)
        for size in range(1, 8):
            symbols = ascii_uppercase[:size]
            for _ in range(24):
                fragments = tuple("".join(rng.choices(symbols, k=rng.randrange(12))) for _ in range(2))
                expected = select(
                    [
                        measure(symbols[0] + "".join(tail), fragments)
                        for tail in itertools.permutations(symbols[1:])
                    ]
                )
                self.assertEqual(expected, optimize(symbols, fragments))
                self.assertEqual(expected.by_breaks.breaks, circle(symbols, fragments).breaks)
                self.assertEqual(expected.by_breaks.breaks == 0, strict(*fragments, (symbols,)))

    def test_packed_keys_have_same_minima(self):
        x = "DABCBAD"
        y = "CEFGAHBJ"
        for n in range(1, 8):
            for i in range(8 - n):
                for j in range(9 - n):
                    groups = partitions(x, y, [(i, j, n)])
                    packed = pack(x, y, groups)
                    a, b = readings(x, y, packed)
                    self.assertEqual(a[i : i + n], b[j : j + n])
                    self.assertEqual(injective(x, groups), len(set(a)) == len(set(x)))
                    p, q = solution(x, y, packed), solution(x, y, groups)
                    self.assertEqual(
                        (p.by_breaks.breaks, p.by_skips.skips), (q.by_breaks.breaks, q.by_skips.skips)
                    )

    def test_optimal_merges_against_all_smaller_keys(self):
        for x, y in (("AAA", "BCDE"), ("ABCCA", "DECBD"), ("AABC", "CBAD"), ("BAB", "CADBE")):
            for n in range(1, min(len(x), len(y)) + 1):
                groups = partitions(x, y, [(0, 0, n)])
                score = solution(x, y, groups)
                result = complete(x, y, groups)
                all_costs = [score.by_breaks.breaks]
                all_separate = [
                    solution(x, "", groups).by_breaks.breaks + solution("", y, groups).by_breaks.breaks
                ]
                for word in itertools.product("ABC", repeat=len(groups)):
                    other = tuple(
                        "".join(group for letter, group in zip(word, groups, strict=True) if letter == a)
                        for a in sorted(set(word))
                    )
                    cost = solution(x, y, other)
                    all_costs.append(cost.by_breaks.breaks)
                    all_separate.append(
                        solution(x, "", other).by_breaks.breaks + solution("", y, other).by_breaks.breaks
                    )
                    self.assertGreaterEqual(cost.by_skips.skips, score.by_skips.skips)
                self.assertEqual(result.cost, min(all_costs))
                self.assertEqual(complete(x, y, groups, True).cost, min(all_separate))
