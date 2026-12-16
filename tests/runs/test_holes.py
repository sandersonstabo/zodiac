import unittest
from collections import Counter
from pathlib import Path

from complete import Frame
from holes import Source, trials
from ranking import fits, verify


class Masks(unittest.TestCase):
    def test_only_visible_corrections(self):
        src = Source("example", "", "EXMPLA", {}, {5: "E"}, {2: "A"})
        self.assertEqual(src.normalize(0, "EXMPLA"), "EXAMPLE")
        self.assertEqual(src.normalize(0, "ExMPLb"), "ExMPLb")
        self.assertEqual(src.normalize(0, "EXmPLA"), "EXmPLE")
        self.assertEqual(src.normalize(2, "MPLA"), "MPLE")

    def test_true_key_and_hidden_group_links(self):
        covered = Counter()
        for mask, answer, bad in trials(Path("data")):
            names = ["id", "x", "y", "normalized", "costs", "stock", "count"]
            row = dict(zip(names, mask, strict=True))
            x, y, t = answer[1:4]
            covered[row["id"].split("-")[0], bool(bad)] += 1
            self.assertTrue(fits(row, x, y, y, "literal"))
            self.assertTrue(fits(row, x, y, t, "normalized"))
            j = row["x"].index("b")
            self.assertFalse(fits(row, x[:j] + ("A" if x[j] != "A" else "B") + x[j + 1 :], y, t, "normalized"))
            altered = row | {"stock": "0" * 26}
            self.assertFalse(fits(altered, x, y, y, "literal"))
        self.assertTrue(covered)
        self.assertTrue(any(edited for _, edited in covered))

    def test_any_repeated_letter_disagreement_is_rejected(self):
        frame = Frame.load(Path("data"), 0, 5)
        x, y = frame.read(next(frame.branches({})))
        self.assertTrue(verify(frame, x, y))
        for j, s in enumerate(frame.layout.y):
            if (frame.layout.x + frame.layout.y).count(s) < 2:
                continue
            changed = y[:j] + ("A" if y[j] != "A" else "B") + y[j + 1 :]
            self.assertFalse(verify(frame, x, changed))
