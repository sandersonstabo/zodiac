import itertools
import unittest

from catalog import classify, windows
from wheels import readings, strict


class Catalog(unittest.TestCase):
    def test_enumeration_against_every_partition(self):
        for x, y in (("ABAC", "CDAC"), ("ABBC", "DAAD"), ("ACB", "BACA"), ("ABCD", "DAB")):
            sites, rows, bad = classify(x, y)
            alphabet = "".join(dict.fromkeys(x + y))
            observed = set()
            for labels in itertools.product(range(len(alphabet)), repeat=len(alphabet)):
                groups = tuple(
                    "".join(s for s, j in zip(alphabet, labels, strict=True) if i == j)
                    for i in sorted(set(labels))
                )
                if not strict(x, y, groups):
                    continue
                a, b = readings(x, y, groups)
                hits = tuple(t for t in windows(x, y) if t[2] == 2 and a[t[0] : t[0] + 2] == b[t[1] : t[1] + 2])
                observed.add(tuple(sites.index(t) for t in hits))
            actual = {tuple(int(i) for i in r[0].split(",") if i) for r in rows}
            self.assertEqual(actual, observed)
            for n in range(len(sites) + 1):
                for v in itertools.combinations(range(len(sites)), n):
                    self.assertEqual(
                        any(set(v) <= set(t) for t in observed), not any(set(t) <= set(v) for t in bad)
                    )
