from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import numpy as np

from src.infill.corpus import EARLY, Windows, conceal, early


class CorpusTest(unittest.TestCase):
    def test_transcripts_exclude_cipher_solutions_and_other_documents(self):
        with TemporaryDirectory() as root:
            path = Path(root)
            for n, name in enumerate(EARLY):
                (path / name).write_bytes(b"t" * (n + 1) + b"!")
            for name in ("1969-11-08-340-cipher-solution.txt",
                         "1969-11-08-340-cipher-solution-corrected.txt",
                         "1969-12-31-other.txt", "1970-04-20-my-name-is.txt"):
                (path / name).write_bytes(b"ANSWER")
            self.assertEqual(list(early(path)), [b"T" * (n + 1) for n in range(7)])
            (path / EARLY[3]).unlink()
            with self.assertRaises(FileNotFoundError):
                list(early(path))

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
