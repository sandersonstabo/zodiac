from fractions import Fraction
from unittest import TestCase
from unittest.mock import Mock

from src.spacing.assessment import Revision, center, classify, corrections, location


class CorrectionTest(TestCase):
    def test_alignment_consumes_only_source_characters(self):
        table = Mock()
        table.read_text.return_value = "x 2 BC-DE BAFFT\n"
        self.assertEqual(corrections(table, {"x": "ABCDE"})["x"], {3: "A", 4: "F", 5: "T"})
        with self.assertRaises(ValueError):
            corrections(table, {"x": "ACBDE"})

    def test_centered_edges_and_rank(self):
        self.assertEqual([center(i, 4, 7) for i in range(1, 8)], [1, 1, 2, 3, 4, 4, 4])
        x = Revision(1, 110, {"B": 60, "C": 1})
        y = Revision(1, 110, {"A": 25, "C": 24})
        self.assertEqual(x.probability(2), Fraction(61, 160))
        a, b = location("x", "AB", 2, {1: x, 2: y}, {1: "C"})
        self.assertEqual(a[5:10], ("B", 1, 2, 1, 1))
        self.assertEqual(b[5:10], ("A", 2, "-", 1, 0))
        self.assertEqual(classify("x", 2, 1, {1: x, 2: y}, {1: "B"})[3:8], (1, "B", 1, 1, 1))
        self.assertEqual(classify("x", 2, 1, {1: x, 2: x}, {1: "B"})[5:8], (2, 0, 1))
