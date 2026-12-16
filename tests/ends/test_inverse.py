from itertools import combinations, permutations
from unittest import TestCase

from alignment import comparison
from census import first, spacings
from hidden import order_flags
from inverse import aligned, completions, possible_inputs, turned, valid
from rebuild import complete, population


class Inverse(TestCase):
    def test_forced_assignments_do_not_merge_colliding_columns(self):
        loc = {c: i for i, c in enumerate("AxByC")}
        self.assertEqual(list(aligned(loc, {i: i % 3 for i in range(5)}, 7)), [])
        cols = {i: i % 4 for i in range(5)}
        for item in aligned(loc, cols, 7):
            self.assertEqual(len(item), 4)
            self.assertFalse({"A", "C"} <= set(item.values()))

    def test_completion_permutations_match_the_remaining_counts(self):
        cache = {}
        letters = "AaCCaFF"
        for forced in [{0: "F", 3: "C"}, {0: "A", 6: "A"}, {0: "x"}, {2: "a", 3: "a"}, {3: "a", 4: "a"}]:
            brute = {"".join(s) for s in permutations(letters) if all(s[i] == c for i, c in forced.items())}
            found = list(completions(letters, forced, cache))
            self.assertEqual(set(found), brute)
            self.assertEqual(len(found), len(brute))

    def test_forced_orders_and_spacing_against_complete_permutations(self):
        x = "ABCDExAA"
        pool = "ABCEx"
        loc = {c: i for i, c in enumerate(turned(pool))}
        cols = {loc[c]: x.index(c) for c in pool}
        for mapping in [cols, dict(enumerate(range(len(pool)))), {i: i % 4 for i in range(5)}]:
            passing = set()
            for word in set(permutations(x)):
                w = "".join(word)
                if comparison(w, loc, mapping)[0] < 4:
                    continue
                if all(order_flags(w, loc, set())[2:4]):
                    passing.add(w)
            self.assertEqual(set(complete(x, loc, mapping)), passing)
            self.assertEqual(set(possible_inputs(x, loc, mapping)), {w for w in passing if spacings(w, loc)})

    def test_equal_and_unequal_rotations_recover_all_assignments(self):
        for x in ["ABxCDyAA", "yAxBACEA", "ABAAxyCA", "xAByACEA", "ByACCAxA", "BAyCAxAC", "AyCAABxC"]:
            capitals = [c for c in first(x) if c.isupper()]
            marks = {"x": 1, "y": 6}
            pool = [0, 2, 3, 4, 5, 7]
            for a, b in [(0, 1), (x.index("x"), x.index("y"))]:
                cols = {i: i % len(x) for i in pool} | {1: a, 6: b}
                brute = set()
                for names in combinations(capitals, 3):
                    for chosen in permutations(pool, 3):
                        loc = marks | dict(zip(names, chosen, strict=True))
                        if comparison(x, loc, cols)[0] < 4:
                            continue
                        if all(order_flags(x, loc, set())[1:4]):
                            brute.add(tuple(sorted(loc.items())))
                self.assertEqual(valid(x, marks, cols, pool), brute)

    def test_parities_and_triple_positions_counted_directly(self):
        for k in range(5):
            counts = {"fixed": 0, "step": 0, "free": 0}
            for seats in permutations(range(1, 13, 2), k):
                for i, j, l in combinations(sorted(set(range(13)) - set(seats)), 3):
                    counts["fixed"] += (i, j, l) == (4, 6, 8)
                    counts["step"] += j - i == l - j == 2
                    counts["free"] += 1
            for rule, filled in counts.items():
                for p in range(4 - k):
                    filled *= 10 - k - p
                for n in [6, 4, 2]:
                    filled *= len(list(combinations(range(n), 2)))
                self.assertEqual(filled, population(k, rule))
