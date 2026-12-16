from itertools import permutations
from unittest import TestCase

from census import (
    abbreviate,
    ends,
    family,
    first,
    keep,
    numbered,
    order,
    restore,
    spacings,
    windows,
)
from chain import inversions, predict


class Alternation(TestCase):
    def test_recover_all_lengths_and_repeated_values(self):
        for m in range(25):
            for text in ("ABCDEFGHIJKLMNOPQRSTUVWXYZ"[:m], ("AABAADD" * 5)[:m]):
                self.assertEqual(restore(ends(text)), text)
                self.assertEqual(ends(restore(text)), text)
                items = list(text)
                alternate = []
                while items:
                    alternate.append(items.pop(-1 if len(alternate) % 2 == 0 else 0))
                self.assertEqual(ends(text), "".join(alternate))

    def test_direct_and_projected_sequences_can_differ(self):
        original = "ABCDXY"
        self.assertEqual(predict(original, "ABCDX", True), "AXBDC")
        self.assertEqual(predict(original, "ABCDX", False), "XADBC")

    def test_family_is_invariant_under_bijective_relabeling(self):
        text = "AZABYCCLBR"
        letters = "AABCLY"
        label = keep(first(text), set(letters))
        translate = dict(zip(first(text), "ABCDEFGHIJ"))
        symbols = "".join(translate[x] for x in text)
        positions = "".join(translate[x] for x in label)
        groups = family(text, letters)
        indexed = numbered(symbols, positions)
        for p in permutations(label):
            s = "".join(p)
            k = "".join(str(label.index(x) + 1) for x in p)
            for level, g in enumerate(groups):
                self.assertEqual(s in g, indexed.get(k, len(groups)) <= level)

    def test_only_single_occurrences_on_the_second_side_qualify(self):
        text = "abcdefghijklm" + "abcde" + "q" * 27
        pairs = list(windows(text, {}, False))
        self.assertEqual(len(pairs), 1)
        self.assertEqual(pairs[0][:5], (0, 13, 13, "abcde", "12345"))
        self.assertEqual(list(windows(text[:-1] + "b", {}, False)), [])
        self.assertEqual(list(windows(text[:-1], {}, False)), [])

    def test_first_sign_for_each_plain_letter(self):
        self.assertEqual(abbreviate("XYYZXA", {"X": "C", "Y": "B", "Z": "B", "A": "C"}), "XYYYXX")

    def test_no_loss_of_repetitions_in_spacing(self):
        self.assertTrue(spacings("ABAC", {"A": 8, "B": 9, "C": 11}))
        self.assertFalse(spacings("ABAC", {"A": 8, "B": 9, "C": 12}))

    def test_inversion_metric(self):
        letters = "ABCDE"
        for p in permutations(letters):
            distance = inversions(letters, p)
            self.assertEqual(distance, inversions(p, letters))
            self.assertEqual(distance + inversions(letters, p[::-1]), 10)
        for invalid in ("AACDE", "ABCD", "ABCDF"):
            with self.assertRaises(ValueError):
                inversions(letters, invalid)

    def test_ordering_checks(self):
        self.assertEqual(order("AXBA", [2, 3, 1, 4]), "XBAA")
        for bad in ([1, 2, 2, 4], [1, 2, 3], [1, 3, 4, 5]):
            with self.assertRaises(ValueError):
                order("AXBA", bad)
