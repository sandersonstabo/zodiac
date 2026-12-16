import random
import unittest
from itertools import product
from pathlib import Path

from complete import Frame
from fragments import occurrences, union_count
from projected import letters


class ShortEvents(unittest.TestCase):
    def test_count_overlapping_products(self):
        rng = random.Random(223985)
        alphabet = "ABCDEFGHIJK"
        for size in (2, 6, 11):
            patterns = []
            union = set()
            for _ in range(size):
                domains = [rng.sample(alphabet, rng.randint(2, 4)) for _ in range(8)]
                patterns.append(sum(letters("".join(chars)) << (26 * i) for i, chars in enumerate(domains)))
                union.update(s for s in product(*domains) if len(set(s)) == 8)
            self.assertEqual(union_count(patterns + patterns), len(union))

    def test_fragment_counts_agree_with_direct_expansion(self):
        f = Frame.load(Path("data"), 0, 5)
        text = "OLDTOCOMONEINCHESRADIANSLOVERALL"
        values = f.layout.bind("OVERASNM")
        values.update(dict(zip(f.layout.y, text, strict=True)))
        missing = "K[f"
        fixed = {s: values[s] for s in f.blocks if s not in missing}
        pairs = set()
        for sites in product(f.common, repeat=len(missing)):
            named = fixed | dict(zip(missing, sites, strict=True))
            key = {s: named[block] for s, block in f.names.items()}
            if f.layout.verify(key, *f.profiles):
                pairs.add(("".join(key[s] for s in f.layout.x), "".join(key[s] for s in f.layout.y)))
        self.assertTrue(any("NAME" in x for x, _ in pairs))
        self.assertTrue(any("NAME" not in x for x, _ in pairs))
        for i, short, both in occurrences(f, fixed, "NAME"):
            hits = {(x, y) for x, y in pairs if ("NAME" in x if i == "any" else x.startswith("NAME", i - 1))}
            self.assertEqual((short, both), (len({x for x, _ in hits}), len(hits)))
