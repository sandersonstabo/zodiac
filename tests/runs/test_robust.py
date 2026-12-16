import unittest
from itertools import permutations
from pathlib import Path

from profiles import key_counts
from robust import compatible, records


class Robust(unittest.TestCase):
    def test_changing_capacity_on_repeat(self):
        self.assertTrue(compatible("ABA", "ABC", "TTT", "TTX", {"T": 2, "X": 2}))
        self.assertFalse(compatible("ABA", "ABC", "TTT", "TTX", {"T": 3, "X": 2}))
        self.assertFalse(compatible("AB", "CDB", "TT", "XXX", {"T": 2, "X": 3}))
        self.assertFalse(compatible("BA", "ABC", "TT", "TTT", {"T": 3}))

    def test_profile_intersection_by_letter_choice(self):
        data = Path("data")
        early, late = (key_counts(data / "solutions" / f"z{n}-key.tsv") for n in (408, 340))
        both = early & late
        single = {c for c in both if early[c] == late[c] == 1}
        closed = {c for c in both if early[c] == late[c]}
        expected = {}
        for a, d, m in permutations(sorted(single), 3):
            left = set(both) - {a, d, m, "L"}
            for e in left:
                for z in left:
                    if e == z and both[e] < 2:
                        continue
                    short = f"{a}{e}L{z}{d}L{d}{m}{d}LL{a}{m}"
                    expected[short] = len(closed - set(short)) >= 2
        actual = {short: common != "-" for short, *_, common in records(data)}
        self.assertEqual(expected, actual)
