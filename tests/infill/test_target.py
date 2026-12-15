import itertools
import unittest

import numpy as np

from src.infill.constraints import Row
from src.infill.passages import readable
from src.infill.search import search
from src.infill.target import Rules, encode, ranked


def predict(inputs, positions):
    p = np.ones((len(inputs), 26))
    p[:, 0] = np.where(inputs[:, 1] == 5, 100, 2)
    p[:, 12] = np.where(inputs[:, 2] == 0, 3, 4)
    return p / p.sum(1, keepdims=True)


class TargetTest(unittest.TestCase):
    def test_open_search_reproduces_scores_without_normalizing_again(self):
        order = [1, 2, 0]
        words = encode("...")
        standard = search(words[None, :], np.array([order]), predict, 37)
        rules = Rules.build(order, [Row((frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZ"),) * 3)], False)
        best = ranked(words, order, predict, rules, 37)
        np.testing.assert_array_equal(standard.strings[0], best.words)
        np.testing.assert_allclose(standard.log_scores[0], best.scores)
        self.assertAlmostEqual(standard.largest_pruned[0], best.discarded)
        self.assertAlmostEqual(best.kept + best.lost, 1)

    def test_search_enforces_unseen_repeats_and_stock_together(self):
        order = [1, 2, 0]
        words = encode("...")
        choices = [Row(tuple(map(frozenset, parts))) for parts in
                   [("A", "AM", "A"), ("B", "AB", "B"), ("M", "AB", "M"), ("X", "FO", "A")]]
        rules = Rules.build(order, choices, True)
        direct = {}
        for letters in itertools.product("ABMFOX", repeat=3):
            word = "".join(letters)
            if not any(row.accepts(word) for row in choices) or set("FM").isdisjoint(word):
                continue
            state = words[None, :].copy()
            p = 1
            for j in order:
                value = ord(word[j]) - 65
                p *= predict(state, [j])[0, value]
                state[0, j] = value
            direct[word] = p
        trial = ranked(words, order, predict, rules, 50)
        observed = [readable(row) for row in trial.words]
        self.assertEqual(set(observed), set(direct))
        np.testing.assert_allclose(np.exp(trial.scores), [direct[word] for word in observed])
        self.assertEqual(trial.lost, 0)
        smaller = ranked(words, order, predict, rules, 1)
        self.assertGreaterEqual(smaller.kept + smaller.lost, sum(direct.values()))
        self.assertTrue(all(readable(row) in direct for row in smaller.words))
