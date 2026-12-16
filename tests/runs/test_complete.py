import random
import unittest
from collections import Counter
from itertools import product
from pathlib import Path

from complete import Frame, draws

from units import changes, locations


class Counts(unittest.TestCase):
    def test_ordinary_vs_labeled_draws(self):
        for units in ("ABBCCCC", "ABCDEFG", "AAABBBCC"):
            capacity = Counter(units)
            for taken, demand, n in product((set(), {"B"}), ([], [1], [2], [1, 2], [2, 2]), range(3)):
                total = 0
                for assignment in product(capacity, repeat=len(demand) + n):
                    prefix = assignment[: len(demand)]
                    if len(set(prefix)) != len(prefix) or taken.intersection(prefix):
                        continue
                    needed = Counter(assignment)
                    for s, d in zip(prefix, demand, strict=True):
                        needed[s] += d - 1
                    total += needed <= capacity
                self.assertEqual(total, draws(capacity, taken, demand, n))

    def test_neighbors(self):
        for original in ("TWO", "ONE", "RADIANS", "INCHES", "THREE"):
            actual = list(changes(original))
            direct = {
                original[:i] + a + original[i + 1 :]
                for i in range(len(original))
                for a in "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
            }
            direct |= {
                original[:i] + a + original[i:]
                for i in range(len(original) + 1)
                for a in "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
            }
            direct |= {original[:i] + original[i + 1 :] for i in range(len(original))}
            direct |= {
                original[:i] + original[i : i + 2][::-1] + original[i + 2 :] for i in range(len(original) - 1)
            }
            self.assertEqual(direct - {original}, {v for _, _, v in actual})
            self.assertEqual(len(actual), len(direct) - 1)

    def test_against_all_extensions_of_partial_keys(self):
        rng = random.Random(909365)
        for pad, length in product((0, 1), (5, 6)):
            f = Frame.load(Path("data"), pad, length)
            starts = f.pin((*enumerate("INCHES", 3), *enumerate("RADIANS", 14)))
            branches = list(f.branches(starts))
            open_branches = list(f.branches({}))
            for i, pair in enumerate(
                (
                    "O9",
                    "A9",
                    "AO",
                    "[M",
                    "09",
                    "AK",
                    "NO",
                    "E9",
                    "zK",
                    "LP",
                    "[J",
                    "J|",
                    "X%",
                    "GJ",
                    "W9",
                    "MA",
                    "DE",
                    "TL",
                )
            ):
                source = rng.choice(branches if i % 2 else open_branches)
                key = source.realize()
                missing = tuple(dict.fromkeys(f.names[c] for c in pair))
                fixed = {c: a for c, a in key.items() if c not in missing}
                total, _ = f.summary(fixed)
                successes = 0
                for letters in product(f.common, repeat=len(missing)):
                    guess = fixed | dict(zip(missing, letters, strict=True))
                    full = {s: guess[alias] for s, alias in f.names.items()}
                    successes += f.layout.verify(full, *f.profiles)
                self.assertEqual(total, successes, (pad, length, pair))

    def test_sum_of_placements(self):
        for length in (5, 6):
            f = Frame.load(Path("data"), 0, length)
            for r, i in ((14, 3), (19, 11), (0, 7), (17, 11)):
                pins = f.pin([*enumerate("RADIANS", r), *enumerate("INCHES", i)])
                broader = f.pin([*enumerate("RADIANS", r), *enumerate("INCH", i), *enumerate("S", i + 5)])
                options = []
                for c in "ABCDEFGHIJKLMNOPQRSTUVWXYZ":
                    narrowed = f.pin([*enumerate("RADIANS", r), *enumerate("INCH" + c + "S", i)])
                    options.append(f.summary(narrowed)[0])
                self.assertEqual(f.summary(broader)[0], sum(options))
                self.assertEqual(f.summary(pins)[0], options[4])
            self.assertEqual(len(set(locations("RADIANS", "INCHES"))), 420)


if __name__ == "__main__":
    unittest.main()
