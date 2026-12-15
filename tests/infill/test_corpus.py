import unittest

import numpy as np

from src.infill.corpus import Windows, conceal


class CorpusTest(unittest.TestCase):
    def test_draw_respects_document_boundaries(self):
        documents = [b"A" * 33, b"X", b"B" * 34, b"Z" * 32]
        batch = Windows.of(documents).get(np.arange(6))
        expected = [doc[i : i + 32] for doc in documents for i in range(len(doc) - 31)]
        self.assertEqual([bytes(row + 65) for row in batch], expected)

    def test_supervision_excludes_visible_and_padding(self):
        source = np.random.default_rng(42)
        rows = source.integers(0, 26, (1024, 32), dtype=np.uint8)
        inputs, labels = conceal(rows, source)
        visible = inputs < 26
        hidden = inputs == 26
        np.testing.assert_array_equal(inputs[visible], rows[visible])
        np.testing.assert_array_equal(labels[hidden], rows[hidden])
        self.assertTrue((labels[~hidden] == -100).all())
        self.assertTrue(hidden.any(1).all())
        self.assertFalse((inputs[:, :13] == 27).any())
        self.assertTrue(np.isin((inputs == 27).sum(1), [0, 19]).all())

    def test_invalid_text_is_rejected(self):
        with self.assertRaises(ValueError):
            Windows.of([b"AB" * 16 + b"0"])
