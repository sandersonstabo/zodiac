import unittest
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product
from pathlib import Path

from alternatives import common_shorts, models, neighbors
from fragments import union_count


@dataclass(frozen=True)
class Holes:
    text: str
    omitted: tuple

    def pins(self, frame):
        pinned = frame.pin((i, c) for i, c in enumerate(self.text) if i not in self.omitted)
        if frame.layout.size == 5:
            pinned["K"] = self.text[30]
        return pinned

    def fits(self, y):
        return all(c == y[i] for i, c in enumerate(self.text) if i not in self.omitted)


def all_readings(frame, holes):
    labels = holes.pins(frame)
    free = sorted(set(frame.blocks) - labels.keys())
    result = defaultdict(list)
    for columns in product(frame.common, repeat=len(free)):
        values = labels | dict(zip(free, columns, strict=True))
        key = {s: values[t] for s, t in frame.names.items()}
        if frame.layout.verify(key, *frame.profiles):
            x = "".join(key[c] for c in frame.layout.x)
            y = "".join(key[c] for c in frame.layout.y)
            if not holes.fits(y):
                raise ArithmeticError("Unmasked letter changed")
            result[x].append(y)
    return result


class InventoryChanges(unittest.TestCase):
    def test_independent_cycles_agree_with_merged_families(self):
        for width, holes in (
            (5, Holes("NGAFIVEINCHESVONERADIANSONAEBLOG", (2, 24))),
            (6, Holes("NGAFIVEINCHESVONERADIANSONAEBLOG", (2, 26))),
            (6, Holes("NGNOOHHONEINCHESFIVERADIANSABLRG", (6, 27))),
            (6, Holes("DGAOOYEBDFORTYINCHESONERADIANSEG", (2, 6))),
        ):
            with self.subTest(width=width, holes=holes):
                panel = models(Path("data"), 0, width)
                a, b = panel["early"], panel["late"]
                left, right = all_readings(a, holes), all_readings(b, holes)
                self.assertTrue(left.keys() & right.keys())
                self.assertEqual(union_count(common_shorts(a, b, holes)), len(left.keys() & right.keys()))
                expected = Counter()
                for x in left.keys() & right.keys():
                    for y, z in product(left[x], right[x]):
                        changes = [(i + 1, p, q) for i, (p, q) in enumerate(zip(y, z, strict=True)) if p != q]
                        if len(changes) == 1:
                            expected[changes[0]] += 1
                actual = Counter()
                for cell, x, y, z, family in neighbors(a, b, holes):
                    self.assertIn(y, left[x])
                    self.assertIn(z, right[x])
                    actual[cell] += family.count
                self.assertEqual(actual, expected)
