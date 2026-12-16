import unittest
from itertools import combinations, permutations, product
from pathlib import Path
from string import ascii_uppercase

from catalog import variants
from flips import (
    Report,
    Source,
    ending,
    flexible,
    indexes,
    observed,
    omit,
    orientations,
    possible,
    relation,
    select,
    value,
)
from whole import repeated


class LastTransposition(unittest.TestCase):
    def test_gapped_transfer(self):
        for order in permutations(range(6)):
            for holes in combinations(range(6), 2):
                row = iter("ABCD")
                text = "".join(" " if i in holes else next(row) for i in range(6))
                self.assertEqual(select(text, order).replace(" ", ""), select("ABCD", omit(order, holes)))

    def test_order_products(self):
        for words in [("ABCDE", "M", "XYZ"), ("A", "B", "CD", "EFG")]:
            expected = {
                "".join(w[::i] for w, i in zip(words, steps, strict=True))
                for steps in product((-1, 1), repeat=len(words))
            }
            actual = [select("".join(words), q) for q in orientations(words)]
            self.assertCountEqual(expected, actual)

    def test_wildcard(self):
        p = ((0, 2), (1, 5), (3, 4))
        for w in product("AB?", repeat=6):
            if w.count("?") != 1:
                continue
            t = "".join(w)

            def distance(a):
                return sum(a[i] != a[j] for i, j in p)

            best = min(distance(t.replace("?", c)) for c in ascii_uppercase)
            self.assertEqual(best, distance(value(t, p)))

    def test_factorized_reversals(self):
        _, x, y = next(variants(Path("data/raw")))
        known = observed(Path("data"))
        phrases = [
            "HALF RADIAN AND AN IN",
            "A RADIAN AND 1 INCHES",
            "HALF A RADIAN ZERO IN",
            "RADIANS AND ? INCHES",
            "11 IN PLUS 40 RADIANS",
        ]
        cases = []
        for phrase in phrases:
            text = phrase.replace(" ", "")
            self.assertEqual(len(text), 17)
            cases.append(Source(text, "sample", tuple(phrase.split())))
        a = Report(x, y, known)
        b = Report(x, y, known)
        flexible(cases, a)
        for c in cases:
            for f, g in product([1, -1], repeat=2):
                turns = ("f" if f == 1 else "r") + ("f" if g == 1 else "r")
                words = c.words + ending
                grid = y[:17][::f] + y[17:][::g]
                for flags in product(*((False,) if len(w) == 1 else (False, True) for w in words)):
                    signs = select(grid, indexes(words, flags))
                    pairs = repeated(signs)
                    self.assertEqual(sorted(pairs), sorted(relation(signs)))
                    b.record(turns, c, signs, *possible(c.reading, pairs))
        self.assertEqual(a.counts, b.counts)
        self.assertEqual(a.fits, b.fits)
        self.assertEqual(a.projections, b.projections)
        self.assertEqual(a.witnesses, b.witnesses)
