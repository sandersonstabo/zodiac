import unittest
import numpy as np

from src.exhaustive.scores import encode, envelope


class Bounds(unittest.TestCase):
    def test_partially_specified_contexts(self):
        rng = np.random.default_rng(604)
        raw = rng.integers(1, 25000, (26, 26, 26), dtype=np.uint32)
        costs = envelope(raw)
        self.assertEqual(costs[26, 26, 26], raw.min())
        for i in range(26):
            self.assertEqual(costs[26, i, 26], raw[:, i, :].min())
            self.assertEqual(costs[i, 26, i], raw[i, :, i].min())
        np.testing.assert_array_equal(costs[:26, :26, :26], raw)

    def test_integer_negative_log(self):
        probabilities = np.array([[1, 2, 1], [2, 4, 2]], dtype=float)
        x = encode(probabilities)
        self.assertEqual(x[0].tolist(), [5678, 2839, 5678])
        self.assertEqual(x[0].tolist(), x[1].tolist())
        with self.assertRaises(ValueError):
            encode(np.array([[1, 0, 1]]))
