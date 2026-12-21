import math
import unittest

from gaps import measures, raw, score


class GapTests(unittest.TestCase):
    def test_weighted_exclusion(self):
        def record(w, m, f, g, h, i):
            return dict(
                dict.fromkeys(raw, 0.0),
                log=math.log(w),
                match=m,
                any_of=g,
                ofthe=f,
                onthe=i,
                any_common=h,
                leaders=f"OFTHE={f},ONTHE={i}",
            )

        records = [record(1, 0.4, 0.3, 0.5, 0.5, 0), record(3, 0.3, 0.1, 0.4, 0.5, 0.05)] * 2
        obs, peak, names = score(records)
        self.assertEqual(names, ["OFTHE", "ONTHE"])
        self.assertAlmostEqual(peak, 3 / 8)
        self.assertAlmostEqual(obs["without_of"][0], 0.7 / 2.3)
        self.assertAlmostEqual(obs["without_three"][0], 0.55 / 2)
        self.assertAlmostEqual(obs["share_three"][0], 0.75 / 1.3)
        self.assertAlmostEqual(obs["other"][0], 0.55 / 4)
        self.assertAlmostEqual(obs["match"][0], 1.3 / 4)
        self.assertAlmostEqual(obs["mass", "OFTHE"][0], 0.6 / 4)
        self.assertAlmostEqual(obs["share", "OFTHE"][0], 0.6 / 1.3)
        self.assertAlmostEqual(obs["mass", "OFTHE"][4], 0.25)
        self.assertAlmostEqual(obs["without_three"][2], obs["without_three"][3])

    def test_absent_matches(self):
        r = dict(dict.fromkeys(raw, 0.0), log=0.0, leaders="")
        vals, peak, words = score([r, r])
        self.assertEqual(words, [])
        self.assertEqual(vals["share_of"][0], "")
        self.assertEqual(vals["match"][0], 0.0)
        self.assertEqual(peak, 0.5)
        with self.assertRaises(ArithmeticError):
            score([r | {"leaders": "ABCDZ=.1"}] * 2)

    def test_inconsistent_exclusion(self):
        r = dict(dict.fromkeys(raw, 0.0), log=0.0, leaders="", match=0.5, any_of=0.65, any_common=0.65)
        with self.assertRaises(ValueError):
            score([r, r])

    def test_split_ties_and_inventory_thresholds(self):
        vals = measures([0.4, 0.8], [0.1, 0.4, 0.7], [0.41, 0.8, 0.09, 0.5, 0.6])
        self.assertAlmostEqual(vals[0], 4.5 / 6)
        self.assertAlmostEqual(vals[1], (0.36 + 0.04 + 0.01 + 0.16 + 0.49) / 5)
        self.assertAlmostEqual(vals[3], 6 / 25)
        self.assertEqual(vals[-3:], (3, 1, 2))
        with self.assertRaises(ValueError):
            measures([0.3], [], [0.0])
