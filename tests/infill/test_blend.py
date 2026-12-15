import unittest

import numpy as np

from src.infill.blend import local_product, path_average
from src.infill.context import close_context, normalized


class BlendTest(unittest.TestCase):
    def test_posterior_resets_with_each_passage(self):
        generator = np.random.default_rng(11)
        neural, local = (normalized(generator.gamma(.25, size=(16, 26))) for _ in range(2))
        rows = np.repeat(np.arange(4), [1, 5, 3, 7])
        truth = generator.integers(0, 26, len(rows))
        mixed = path_average(neural, local, truth, rows)
        for i, row in enumerate(rows):
            prefix = np.flatnonzero(rows[:i] == row)
            first = neural[prefix, truth[prefix]].prod()
            second = local[prefix, truth[prefix]].prod()
            reference = (first * neural[i] + second * local[i]) / (first + second)
            np.testing.assert_allclose(mixed[i], reference, rtol=1e-11)

    def test_transition_product_across_gaps(self):
        generator = np.random.default_rng(45)
        table = normalized(generator.random((475255, 26), dtype=np.float32))
        cases = generator.integers(0, 28, size=(96, 9))
        cases[:, 4] = 26
        for i in range(4):
            cases[i:i+8, i] = 27
            cases[24+i:32+i, 5+i] = 26
        np.testing.assert_allclose(local_product(table, cases), close_context(table, cases),
                                   rtol=1e-12, atol=0)
