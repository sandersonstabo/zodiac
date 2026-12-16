import unittest
from itertools import product

from src.boxes.rows import boxes, split
from src.infill.constraints import BORROW, Row, placements


class PartitionTest(unittest.TestCase):
    def test_first_required_character(self):
        for domain in product(["MF", "PM", "FA", "PMFA", "P"], repeat=3):
            row = Row(tuple(map(frozenset, domain)))
            parts = list(split(row, True))
            self.assertEqual([row], list(split(row, False)))
            for text in product(*domain):
                self.assertEqual(bool(set(text) & BORROW), sum(p.accepts(text) for p in parts))

    def test_joint_coverage(self):
        for case in placements():
            groups = dict(boxes(case))
            counts = case.sizes()
            self.assertEqual(counts[1], sum(row.size() for row in groups["key"]))
            self.assertEqual(counts[2], sum(row.size() for row in groups["inventory"]))
            if "supplied" in groups:
                given = case.constrain("."*5+"YOUAND"+"."*21)
                self.assertEqual(given.sizes()[2], sum(row.size() for row in groups["youand"]))
                for row in groups["youand"]:
                    self.assertTrue(all(a <= b for a, b in zip(row.choices, groups["supplied"][0].choices)))
