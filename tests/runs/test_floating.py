import random
import unittest
from itertools import product
from pathlib import Path
from string import ascii_uppercase

from floating import Board, modes
from wheels import strict


def direct(board, fixed):
    free = set(board.marks) - set(fixed)
    bins = [0] * 4
    for values in product(ascii_uppercase, repeat=len(free)):
        key = fixed | dict(zip(free, values, strict=True))
        if len({key[s] for s in board.short}) != len(board.short):
            continue
        groups = {}
        for c, target in board.names.items():
            a = key[target]
            groups[a] = groups.get(a, "") + c
        failures = sum(not strict(board.short, board.long, [g]) for g in groups.values())
        bins[failures] += 1
    return tuple(bins)


class Floating(unittest.TestCase):
    def test_unconditional_against_opposite_events(self):
        board = Board.load(Path("data"), "Y")
        n, one, both, three = board.counts({})
        expected = 26**8 * 25**16 * 24**5
        opposite = 26**8 * 25 * (26**20 - 25**5 * 26**15 - 25**20 + 24**5 * 25**15)
        self.assertEqual((n, one, both, three), (expected, 26**29 - expected - opposite, opposite, 0))

    def test_against_complete_cycle_search(self):
        rng = random.Random(31587909)
        for mode in modes:
            board = Board.load(Path("data"), mode)
            letters = (*"CO9", *board.short)
            for pair in (
                "C9",
                "CO",
                "9O",
                "AP",
                "L9",
                "PW",
                "EO",
                "AC",
                "W9",
                "z[",
                "AJ",
                "DG",
                "%T",
                *["".join(rng.sample(letters, 2)) for _ in range(6)],
            ):
                missing = {board.names[s] for s in pair}
                key = {s: rng.choice(ascii_uppercase[:12]) for s in board.marks}
                key.update(zip(board.short, rng.sample(ascii_uppercase[:12], len(board.short)), strict=True))
                fixed = {s: a for s, a in key.items() if s not in missing}
                self.assertEqual(board.counts(fixed), direct(board, fixed), (mode, pair, fixed))

    def test_phrase_splits_by_next_letter(self):
        for mode in modes:
            board = Board.load(Path("data"), mode)
            for phrase, i in (("ONEINCHANDARADIAN", 8), ("INCHES", 3), ("RADIANS", 12)):
                initial = list(enumerate(phrase, i))
                for j in (0, 5, 8, 25, 27, 30, 31):
                    expected = board.counts(board.pin(initial))
                    sub = [board.counts(board.pin([*initial, (j, c)])) for c in ascii_uppercase]
                    self.assertEqual(expected, tuple(map(sum, zip(*sub, strict=True))), (mode, i, j))
