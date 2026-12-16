import unittest
from collections import Counter
from itertools import product
from pathlib import Path

from blocks import angle, distance, masks, readings, words
from complete import Frame
from families import expand, restore


class Blocks(unittest.TestCase):
    def test_pinned_versus_complete_cartesian_search(self):
        f = Frame.load(Path("data"), 0, 5)
        sample = ["TWO"]
        actual = set(masks(f, sample))
        expected = set()
        for x, y in product(readings(sample, angle, False), readings(sample, distance, False)):
            for xx, yy in (
                [(x, y)]
                + [(t, y) for t in readings(sample, angle, True)]
                + [(x, t) for t in readings(sample, distance, True)]
            ):
                altered = xx if xx.kind != "exact" else yy
                for r, t in product(range(33 - xx.length), range(33 - yy.length)):
                    if set(range(r, r + xx.length)) & set(range(t, t + yy.length)):
                        continue
                    letters = list(enumerate(xx.text, r)) + list(enumerate(yy.text, t))
                    pin = f.pin(letters)
                    if pin is None:
                        continue
                    side = altered.unit if altered.kind != "exact" else "-"
                    info = (
                        altered.kind,
                        side,
                        altered.changed,
                        altered.position,
                        r + 1,
                        t + 1,
                        xx.name,
                        xx.number,
                        xx.term,
                        yy.name,
                        yy.number,
                        yy.term,
                    )
                    expected.add((info, tuple(sorted(pin.items()))))
        self.assertTrue(expected)
        self.assertEqual(expected, actual)

    def test_one_swap_complete_pairs(self):
        f = Frame.load(Path("data"), 0, 5)
        names = words(Path("src/Zodiac/Numbers/Statements.lean"))
        row = {
            "angle_start": 11,
            "distance_start": 24,
            "angle_name": "ELEVEN",
            "angle_number": "ELEVEN",
            "angle": "RADIANS",
            "distance_name": "TWO",
            "distance_number": "TWO",
            "distance": "INCEHS",
        }
        self.assertIn(row["angle_name"], names)
        r = "ELEVENRADIANS"
        t = "TWOINCEHS"
        pin = f.pin((*enumerate(r, 10), *enumerate(t, 23)))
        row["readings"] = sum(q.count for q in f.branches(pin))
        checked = set()
        for x, y, normalized, demand, stock, count in expand(f, row):
            total = 0
            alphabet = [chr(65 + i) for i, s in enumerate(stock) if int(s)]
            capacity = Counter({chr(65 + i): int(s) for i, s in enumerate(stock)})
            for choice in product(alphabet, repeat=len(demand)):
                key = {97 + i: c for i, c in enumerate(choice)}
                a = x.translate(key)
                if len(set(a)) != len(f.layout.short):
                    continue
                used = Counter("".join(c * int(n) for c, n in zip(choice, demand, strict=True)))
                if not used <= capacity:
                    continue
                b = y.translate(key)
                fixed = dict(zip(f.layout.x + f.layout.y, a + b, strict=True))
                self.assertEqual("".join(fixed[s] for s in f.layout.x + f.layout.y), a + b)
                if total % 101 == 0:
                    self.assertTrue(f.layout.verify(fixed, *f.profiles))
                self.assertEqual(normalized.translate(key), restore(row, b))
                self.assertNotIn((a, b), checked)
                checked.add((a, b))
                total += 1
            self.assertEqual(total, count)
        self.assertEqual(len(checked), row["readings"])

    def test_restore_two_orders(self):
        for a, b in (("ONERADIANS", "ONEINCHES"), ("NERADIANS", "ONEINCHES"), ("ONERADIANS", "ONEIINCHES")):
            for t in (True, False):
                y = a + "PQ" + b if t else b + "PQ" + a
                row = {
                    "angle_start": y.index(a) + 1,
                    "distance_start": y.index(b) + 1,
                    "angle_number": a[:-7],
                    "angle": a[-7:],
                    "distance_number": b[:3],
                    "distance": b[3:],
                    "angle_name": "ONE",
                    "distance_name": "ONE",
                }
                self.assertEqual(restore(row, y), "ONERADIANSPQONEINCHES" if t else "ONEINCHESPQONERADIANS")
