from collections import Counter
from itertools import permutations, product
from string import ascii_uppercase
from unittest import TestCase

from src.short.audit import Model
from src.short.support import LONG, SHORT, bind, classes, complete, layouts, rings


def brute(a, b):
    if not a and not b:
        return True
    return any(all(x in ("".join(p))*(1+len(x)) for x in [a, b]) for p in permutations(set(a+b)))


class Support(TestCase):
    def test_two_independent_phases(self):
        words = ["".join(t) for n in range(4) for t in product("ABC", repeat=n)]
        for a in words:
            for b in words:
                self.assertEqual(any(True for _ in rings(a, b)), brute(a, b), (a, b))

    def test_exact_placement_class(self):
        positions = dict(layouts())
        for row in classes():
            available = set()
            for (r, i), m in positions.items():
                target = complete(row.witness, m)
                if target:
                    available.add((r, i))
                    self.assertEqual(target[r-1:r+6], "RADIANS")
                    self.assertEqual(target[i-1:i+5], "INCHES")
                    self.assertIsNotNone(bind(zip(SHORT+LONG, row.witness+target, strict=True)))
            self.assertEqual(available, set(row.support))


class WordCounts(TestCase):
    def test_substitutions(self):
        model = Model(Counter(["A", "AA", "BA", "BA", "BAC", "DC", "DA"]))
        for text in ["BA", "BAC", "BAD", "ABA"]:
            for clipped in [False, True]:
                sources = (text[:i]+b+text[i+1:] for i, a in enumerate(text) for b in ascii_uppercase if a != b)
                expected = sum(model.mass(f, clipped)[0] for f in sources)
                self.assertEqual(model.mass(text, clipped)[1], expected)
