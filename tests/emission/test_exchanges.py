from unittest import TestCase

from exchanges import actual, alternatives, compare, selected, selected_sites


def example():
    base = {
        k: {
            "truth": "ABCDEFGHI"[k],
            "score": "0.3",
            "top": "ABCDEFGHI"[k],
            "probability": "0.8",
            "tv": "0.1",
            "rank": "1",
            "first": "X",
            "second": "X",
            "site": s,
            "linked": str(int(s != "0")),
            "logp": "-0.5",
            "rse": "0.03",
            "primary": "1",
            "tier": "1",
            "model": "z340",
            "code": "z408",
            "supported": "1",
        }
        for k, s in enumerate("02401035", 1)
    }
    groups = {
        order: {k: dict(r, score=("0.6" if r["site"] == "2" else "0.2"), logp="-0.7") for k, r in base.items()}
        for order in alternatives
    }
    return {actual: base, **groups}, base


class Exchanges(TestCase):
    def test_all_disjoint_pairs_have_distinct_fixed_site(self):
        for s in actual:
            matching = [o for o in alternatives if s in selected_sites(o, "fixed")]
            self.assertEqual(len(matching), 3)
            for order in matching:
                self.assertEqual(selected_sites(order, "moved"), set(actual) - {s})
                self.assertEqual("".join(order[int(i) - 1] for i in order), actual)

    def test_mean_uses_observed_links_instead_of_storage_order(self):
        values = {(part, order): result for part, order, result in compare(*example())}
        self.assertAlmostEqual(values["fixed", selected][3], 0.3)
        self.assertAlmostEqual(values["moved", selected][3], -0.1)
        self.assertAlmostEqual(values["shared", selected][3], -0.02)
        self.assertAlmostEqual(values["fixed", "mean"][3], -0.02)
        self.assertAlmostEqual(values["shared", "repeat"][3], 0)
        self.assertAlmostEqual(values["shared", selected][7], 0.2)
        self.assertEqual(values["shared", selected][9], 1)

    def test_mispaired_truth_and_renumbering(self):
        for key in ("truth", "site", "logp"):
            groups, previous = example()
            groups[selected][1][key] = "2"
            with self.assertRaises(ValueError):
                list(compare(groups, previous))
