import itertools
import unittest

import numpy as np

from src.infill.frontier import verify
from src.infill.passages import Passages, fill_order
from src.infill.search import search


def skew(rows, positions):
    a = np.full((len(rows), 26), 0.001)
    a[:, 0] = np.where(positions == 0, 0.6, np.where(rows[:, 0] == 0, 0.5, 0.92))
    a[:, 1] = 0.976 - a[:, 0]
    return a


class BeamTest(unittest.TestCase):
    def test_kept_best_can_lose_to_an_earlier_discard(self):
        rows = np.array([[26, 26]])
        order = np.array([[0, 1]])
        greedy = search(rows, order, skew, 1)
        two = search(rows, order, skew, 2)
        self.assertEqual(greedy.strings[0, 0].tolist(), [0, 0])
        self.assertFalse(greedy.certified()[0])
        self.assertTrue(two.certified()[0])
        self.assertEqual(two.strings[0, 0].tolist(), [1, 0])
        np.testing.assert_array_equal(two.ranks(rows * 0), [2])

    def test_frontier_recovers_an_initially_pruned_winner(self):
        rows = np.array([[26, 26]])
        order = np.array([[0, 1]])
        greedy = search(rows, order, skew, 1)
        result = verify(rows[0], order[0], skew, greedy.log_scores[0, 0] - 1e-8, 1)
        self.assertEqual(result.strings.tolist(), [[1, 0], [0, 0]])
        self.assertLess(result.discarded, result.scores[-1])
        self.assertEqual(result.evaluated, 3)
        self.assertEqual(result.largest, 2)

    def test_all_leaves_match_independent_product(self):
        rows = np.array([[26, 26], [26, 26]])
        order = np.array([[0, 1], [1, 0]])
        exhaustive = search(rows, order, skew, 26 * 26)
        np.testing.assert_allclose(np.exp(exhaustive.log_scores).sum(1), 1)
        for i in range(2):
            scores = {}
            for a, b in itertools.product(range(26), repeat=2):
                digits = (a, b)
                before = rows[i : i + 1].copy()
                value = 1.0
                for at in order[i]:
                    value *= skew(before, np.array([at]))[0, digits[at]]
                    before[0, at] = digits[at]
                scores[digits] = value
            observed = [scores[tuple(r)] for r in exhaustive.strings[i]]
            np.testing.assert_allclose(np.exp(exhaustive.log_scores[i]), observed)
            np.testing.assert_allclose(observed, sorted(scores.values(), reverse=True))

    def test_restored_context_does_not_leak_future_letters(self):
        masks = np.array([[True, False, True, False, True], [False, True, True, True, True]])
        truth = np.array([[1, 2, 3, 4, 5], [3, 4, 1, 5, 6]])
        cases = Passages.build("fixture", truth, masks)
        self.assertEqual(fill_order(masks[0]), [2, 0, 4])
        for mode in ["single", "open", "restored"]:
            indices, at, inputs, labels = cases.probes(mode)
            self.assertTrue((inputs[np.arange(len(at)), at] == 26).all())
            np.testing.assert_array_equal(labels, truth[indices, at])
            observed = (inputs == 26).sum(1).tolist()
            self.assertEqual(observed, {
                "single": [1] * 7, "open": [3] * 3 + [4] * 4, "restored": [3, 2, 1, 4, 3, 2, 1]
            }[mode])

    def test_visible_site_cannot_be_filled(self):
        with self.assertRaises(ValueError):
            search(np.array([[26, 1]]), np.array([[1]]), skew, 1)
