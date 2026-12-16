from unittest import TestCase

from src.short.sites import Positions, measure, place
from src.short.support import SHORT, bind, complete


class Sites(TestCase):
    def test_compressed_placements(self):
        index = Positions()
        for text in ("ONTHEDEFEATOF", "UPONLILTLEOUT", "SOUTHTHEHOUSE", "AONDIVISIDNAS"):
            code, signs = index.profile(text)
            key = bind(zip(SHORT, text, strict=True))
            expect = "".join(s for s in "AN0M" if key[s] == "E") or "-"
            self.assertEqual(expect, signs)
            for j, v in enumerate(index.options):
                ok = any(complete(text, m) is not None for m in place(*v.pair))
                self.assertEqual(ok, bool(code & (1 << j)), (text, v))

    def test_indispensable_replacement(self):
        index = Positions()
        code, _ = index.profile("ONTHEDEFEATOF")
        family = [(j, v) for j, v in enumerate(index.options) if v.operation == "replace"]
        terms = set(measure(code, {"replace": family}))
        self.assertIn(("replace", "I5", "only"), terms)
        for j, v in family:
            if v.position == "I5":
                continue
            extra = set(measure(code | (1 << j), {"replace": family}))
            self.assertIn(("replace", "I5", "new"), extra)
            self.assertNotIn(("replace", "I5", "only"), extra)
            self.assertNotIn(("replace", v.position, "only"), extra)
