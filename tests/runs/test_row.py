import unittest
from itertools import product
from string import ascii_uppercase

from masks import complete
from row import repairs, suffix, trials


class LastRow(unittest.TestCase):
    def test_null_layouts(self):
        forms = (
            "HALFRADIANANDANIN",
            "HALFARADIANZEROIN",
            "A3+BBBAABBAAABBDA",
            "RSBABADADADADADAD",
            "ABCDEFGHIFKLMFNOP",
        )

        def direct(i, j, tail, heading, alphabetic):
            return sum(
                s[5] == s[13] and s[0] == tail[i] and s[1] == tail[j]
                for r in forms
                if not alphabetic or r.isalpha()
                for s in [r[::heading]]
            )

        for kind, i, j, *row in trials(forms):
            if kind == "layout":
                self.assertEqual(
                    row,
                    [
                        direct(i - 1, j - 1, suffix[::q], p, b)
                        for b, p, q in product([False, True], (1, -1), (1, -1))
                    ],
                )
            else:
                t = "".join(suffix[((j + k) * i + min(0, i)) % len(suffix)] for k in range(len(suffix)))
                self.assertEqual(row[0], t)
                self.assertEqual(row[1:], [direct(8, 14, t, p, b) for b, p in product([False, True], (1, -1))])

    def test_minimal_repairs(self):
        pairs = [(0, 4), (1, 3)]
        for letters in product("ABC", repeat=5):
            text = "".join(letters)
            candidates = [
                (text[:i] + c + text[i + 1 :], i + 1) for i in range(len(text)) for c in "ABC" if c != text[i]
            ]

            def works(v):
                return all(v[i] == v[j] for i, j in pairs)

            expected = [(text, 0)] if works(text) else [t for t in candidates if works(t[0])]
            self.assertCountEqual(list(repairs(text, pairs)), expected)

    def test_key_completions(self):
        signs = "ABCDEFEGEHCAG"
        mask = "AB?D???F?D?AF"
        answers = set(complete(signs, mask))
        expected = {f"AB{c}D{e}{f}{e}F{e}D{c}AF" for c, e, f in product(ascii_uppercase, repeat=3)}
        self.assertEqual(answers, expected)
        for wrong in ["AB?D???F?D?BF", "AB?D???F?DCAF", "AB?D?GF??D?AF"]:
            with self.assertRaises(ValueError):
                next(complete(signs, wrong))
