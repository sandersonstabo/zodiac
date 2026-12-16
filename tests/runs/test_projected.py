import random
import unittest
from itertools import product
from pathlib import Path

from complete import Frame
from projected import accepts, compact, compile_sets, letters, match, projected, sequence
from ranking import verify


def exemplify(frame, x, both):
    s = dict(zip(frame.layout.x, x, strict=True))
    a = s["A"]
    end = next(c for c in "BFGMPUVWY" if c not in x) if frame.layout.size == 5 else s["K"]
    term = "RADIANS" if both else "RAEIANS"
    main = "OL" + term[:-1] if a == "S" else term + ("O" if a == "L" else "L")
    return a * 2 + "EETCT" + s["["] + a + s["M"] + "OINCHES" + main + x[:5] + end + a


class DistinctReadings(unittest.TestCase):
    def test_union_on_overlapping_products(self):
        rng = random.Random(14543)
        alpha = "ABCDEFGHIJ"
        masks = {}
        for i in range(32):
            box = sum(letters("".join(rng.sample(alpha, rng.randint(5, 9)))) << (26 * j) for j in range(8))
            masks[box] = 1 << i
        machine = compile_sets(masks)
        for _ in range(500):
            s = rng.sample(alpha, 8)
            self.assertEqual(machine.apply(s), match(masks, s))
        for p in list(masks):
            masks[p & ~(letters("EFG") << 26)] = 0
        reduced = compact(masks)
        for _ in range(150):
            s = rng.sample(alpha, 8)
            self.assertEqual(any(accepts(p, s) for p in masks), any(accepts(p, s) for p in reduced))

    def test_construction_against_rotation(self):
        rng = random.Random(185252)
        for pad, n, both, a in product((0, 1), (5, 6), (False, True), "LOS"):
            frame = Frame.load(Path("data"), pad, n)
            count = n - 2
            front = sorted(c for c, v in frame.common.items() if v >= 2 and c != a and (not both or c != "D"))
            for _ in range(48):
                start = [a, *rng.sample(front, count - 1)]
                if not both and "D" not in start:
                    start[1] = "D"
                rest = sorted(c for c in frame.common if c not in start and c not in "CH")
                free = start + rng.sample(rest, 8 - count)
                key = dict(zip("AN0KEzM[", free, strict=True))
                x = "".join(key[c] for c in frame.layout.x)
                y = exemplify(frame, x, both)
                self.assertTrue(verify(frame, x, y))
                self.assertIn("INCHES", y)
                if both:
                    self.assertIn("RADIANS", y)

    def test_domains_against_fixed_completion(self):
        rng = random.Random(78457)
        for pad, n in product((0, 1), (5, 6)):
            f = Frame.load(Path("data"), pad, n)
            for text, start in (("INCHES", 11), ("INCEHS", 26), ("INCES", 12), ("ILCHES", 7), ("INCHSE", 21)):
                fixed = f.pin(
                    (*enumerate(text, start), *enumerate("RADIANS", 14 if start < 10 or start > 20 else 17))
                )
                if fixed is None:
                    continue
                original = list(projected(f, fixed))
                masks = compact(set(original))
                for b in list(f.branches(fixed))[:8]:
                    full = b.realize()
                    values = [full[c] for c in sequence]
                    for _ in range(8):
                        key = values.copy()
                        if rng.randrange(2):
                            key[rng.randrange(8)] = rng.choice(sorted(set(f.common) - set(key)))
                        anchored = dict(zip(sequence, key, strict=True))
                        agrees = all(anchored.get(s, v) == v for s, v in fixed.items())
                        possible = agrees and any(f.branches(fixed | anchored))
                        self.assertEqual(possible, any(accepts(p, key) for p in masks))


if __name__ == "__main__":
    unittest.main()
