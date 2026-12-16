import unittest
from collections import Counter
from itertools import permutations
from math import comb
from random import Random

from keyboard import Rule, board, distribution, near, rooks


def brute(pool, rows):
    counts = Counter(sum(c in row for c, row in zip(order, rows)) for order in permutations(pool))
    totals = [counts[i] for i in range(len(rows) + 1)]
    moments = tuple(sum(comb(k, i) * v for k, v in counts.items()) for i in range(len(totals)))
    return totals, moments


class Keyboard(unittest.TestCase):
    def test_labeled_slots(self):
        random = Random(15)
        self.assertEqual(brute("AAA", ["A"]), distribution(3, rooks("AAA", ["A"])))
        for _ in range(140):
            pool = "".join(random.choices("ABCDE", k=random.randrange(8)))
            rows = [
                "".join(c for c in sorted(set(pool)) if random.choice([False, True]))
                for j in range(random.randrange(len(pool) + 1))
            ]
            self.assertEqual(brute(pool, rows), distribution(len(pool), rooks(pool, rows)))

    def test_keyboard_stagger(self):
        for center, neighbors in [
            ("S", "ADWEXZ"),
            ("Q", "WA"),
            ("P", "OL"),
            ("M", "NJK"),
            ("Z", "XAS"),
            ("B", "GNVH"),
        ]:
            self.assertEqual(
                {c for c in "ABCDEFGHIJKLMNOPQRSTUVWXYZ" if near(Rule.KEYS, center, c)}, set(neighbors)
            )
            self.assertEqual(
                {c for c in "ABCDEFGHIJKLMNOPQRSTUVWXYZ" if near(Rule.KEYS, c, center)}, set(neighbors)
            )

    def test_pool_conditions(self):
        data = {"S": "Z", "k": "I", "z": "X", "*": "S", "Q": "A", "E": "A"}
        for rule in Rule:
            for upper in (False, True):
                for fixed in (False, True):
                    b = board(data, rule, upper, fixed)
                    self.assertEqual(set(b.signs), set("SQE" if upper else "SkQE"))
                    self.assertEqual(len(b.pool), len(b.signs) if fixed else len(data))
                    self.assertEqual(brute(b.pool, b.rows), distribution(len(b.pool), rooks(b.pool, b.rows)))
                    if rule == Rule.KEYS:
                        self.assertEqual(set(b.hits), set("SQ" if upper else "SkQ"))
