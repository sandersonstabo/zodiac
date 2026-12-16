from itertools import permutations, product
from math import prod
from unittest import TestCase

from src.short.frequency import injections


class DistinctLetters(TestCase):
    def test_against_all_emissions(self):
        frequencies = [2, 1, 5, 4]
        total = sum(frequencies)
        for size in range(4):
            count = injections(frequencies[:size], total)
            for n in range(5):
                for lengths in product(range(1, 4), repeat=n):
                    same, nearby = 0, 0
                    for assignment in permutations(range(size), n):
                        row = [a for a, width in zip(assignment, lengths, strict=True) for _ in range(width)]
                        same += prod(frequencies[x] for x in row)
                        for i, old in enumerate(row):
                            others = prod(frequencies[x] for j, x in enumerate(row) if j != i)
                            nearby += sum(f*others for j, f in enumerate(frequencies) if j != old)
                    self.assertEqual(count(lengths), (same, nearby))
