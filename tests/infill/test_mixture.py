import itertools
import unittest

import numpy as np

from src.infill.context import conditional, normalized
from src.infill.mixture import compare
from src.infill.threshold import verify


def neural(text, positions):
    center = (text.sum(axis=1) * 3 + positions * 13) % 26
    return normalized(1 / (1 + (np.arange(26) - center[:, None]) ** 2.0))


class MixtureTest(unittest.TestCase):
    def test_paths_match_exhaustive_distribution(self):
        rng = np.random.default_rng(107)
        weights = normalized(rng.random((475255, 26), dtype=np.float32))
        rows = np.array([[26, 3, 7, 26, 21, 27], [26, 3, 7, 26, 21, 27], [2, 26, 26, 5, 25, 24]])
        order = np.array([[0, 3], [3, 0], [1, 2]])
        paths = compare(rows, order, neural, {"test": weights}, 676)
        for j, (source, sites) in enumerate(zip(rows, order)):
            distribution = np.ones((676, 3))
            assignments = np.asarray(list(itertools.product(range(26), repeat=2)))
            states = np.repeat(source[None, :], len(assignments), axis=0)
            for site, values in zip(sites, assignments.T):
                positions = np.full(len(states), site)
                selection = np.arange(len(states)), values
                first = neural(states, positions)[selection]
                second = conditional(weights, states, positions)[selection]
                distribution *= np.column_stack((first, second, (first + second) / 2))
                states[:, site] = values
            for name, expected in (("step_test", distribution[:, 2]),
                                   ("path_test", distribution[:, :2].mean(axis=1))):
                result = paths[name]
                text = result.strings[j]
                permutation = text[:, sites[0]] * 26 + text[:, sites[1]]
                np.testing.assert_array_equal(np.sort(permutation), np.arange(676))
                np.testing.assert_allclose(np.exp(result.log_scores[j]), expected[permutation], rtol=1e-12)
                self.assertTrue((np.diff(result.log_scores[j]) <= 0).all())
                self.assertAlmostEqual(np.exp(result.log_scores[j]).sum(), 1)
                limit = np.sort(expected)[-24] * 0.99999
                complete = verify(source, sites, neural, weights, name.startswith("path_"), limit, 7)
                keep = np.flatnonzero(expected >= limit)
                reference = keep[np.argsort(-expected[keep])]
                np.testing.assert_array_equal(complete.strings, states[reference])
                np.testing.assert_allclose(np.exp(complete.scores), expected[reference], rtol=1e-12)
                self.assertLess(complete.discarded, np.log(limit))
