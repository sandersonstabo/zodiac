import itertools
import random
import unittest
from collections import Counter

from src.infill.constraints import BORROW, LETTERS, conflicts, intersections, placements
from src.infill.witness import construct


def fragment(signs):
    cycle = "".join(dict.fromkeys(signs))
    return signs in cycle * (len(signs) + 1)


class ConstraintsTest(unittest.TestCase):
    def test_pairwise_projection_agrees_with_first_occurrence_period(self):
        for width in range(1, 8):
            for signs in itertools.product("ABC", repeat=width):
                word = "".join(signs)
                self.assertEqual(not conflicts(word), fragment(word), word)

    def test_constructed_text_reproduces_the_key_and_cycles_in_every_branch(self):
        rng = random.Random(20261215)
        for case in placements():
            signatures = set()
            for row in case.rows():
                sample = "".join(rng.choice(sorted(domain)) for domain in row.choices)
                trial = construct(case, sample)
                self.assertIsNotNone(trial, sample)
                self.assertEqual(trial.local(), not case.borrow or not BORROW.isdisjoint(sample))
                signature = tuple(letter for s, letter in zip(case.signs, sample)
                                  if case.signs.count(s) > 1)
                self.assertNotIn(signature, signatures)
                signatures.add(signature)
                if row.size(BORROW) > 0:
                    without = "".join(min(domain - BORROW) for domain in row.choices)
                    trial = construct(case, without)
                    self.assertIsNotNone(trial)
                    self.assertEqual(trial.local(), not case.borrow)

    def test_all_letters_at_free_sites_match_direct_cycle_reconstruction(self):
        rng = random.Random(53)
        for case in placements():
            signs = case.signs
            rows = list(case.rows())
            for row in rng.sample(rows, min(2, len(rows))):
                base = "".join(rng.choice(sorted(d)) for d in row.choices)
                for s, n in Counter(signs).items():
                    if case.visible[signs.index(s)] != ".":
                        continue
                    same = [r for r in rows if all(
                        c in domain for t, c, domain in zip(signs, base, r.choices) if s != t
                    )]
                    for letter in LETTERS:
                        candidate = "".join(letter if t == s else c for t, c in zip(signs, base))
                        predicted = any(r.accepts(candidate) for r in same)
                        actual = construct(case, candidate)
                        self.assertEqual(predicted, actual is not None, (s, n, candidate))

    def test_two_overlapping_constraints_count_by_exhaustion(self):
        case, _ = next(intersections(list(placements())))
        base = min(case.rows(), key=lambda r: r.size())
        pattern = list("".join(min(domain) for domain in base.choices))
        pattern[0] = pattern[25] = pattern[28 - 1] = "."
        subset = case.constrain("".join(pattern))
        direct = set()
        supplied = set()
        for c, d in itertools.product(LETTERS, repeat=2):
            pattern[0] = pattern[25] = c
            pattern[27] = d
            trial = construct(case, "".join(pattern))
            if trial:
                direct.add(trial.text)
                if trial.local():
                    supplied.add(trial.text)
        self.assertEqual(subset.sizes()[1:], (len(direct), len(supplied)))
