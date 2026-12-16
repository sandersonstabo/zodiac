import itertools
import unittest

from copied import completions, conflicts, letters, sources


def fits(key, x, y):
    for a in set(key.values()):
        symbols = "".join(s for s in key if key[s] == a)
        parts = ["".join(s for s in word if key[s] == a) for word in (x, y)]
        if not any(
            all(t in "".join(cycle) * (len(t) + 1) for t in parts) for cycle in itertools.permutations(symbols)
        ):
            return False
    return True


class SignEdits(unittest.TestCase):
    def test_repairs(self):
        for y in ("AACB", "DEED", "CAAB", "ABCDE", "CCC"):
            x = "BCB"
            choices = set(y + x + "~")
            edits = {y}
            for i in range(len(y) + 1):
                edits.update(y[:i] + s + y[i:] for s in choices)
                if i < len(y):
                    edits.add(y[:i] + y[i + 1 :])
                    edits.update(y[:i] + s + y[i + 1 :] for s in choices)
                if i + 1 < len(y):
                    edits.add(y[:i] + y[i + 1] + y[i] + y[i + 2 :])
            phrases = [
                "".join(p) for n in range(len(y) - 1, len(y) + 2) for p in itertools.product("AB", repeat=n)
            ]
            expect = {
                (z, p)
                for z in edits
                for p in phrases
                if len(z) == len(p) and all(p[z.index(c)] == p[j] for j, c in enumerate(z))
            }
            self.assertEqual({(z, p) for _, _, z, p, _ in sources(x, y, phrases)}, expect)

    def test_joint_cycles(self):
        for x, y in (("BEADB", "BDAC"), ("BAEA", "BBCD"), ("ABAEB", "ACDC")):
            for p in itertools.product("AB", repeat=len(y)):
                key = letters(y, p)
                if not key:
                    continue
                v = {s for s, _ in completions(x, y, key, "AB")}
                expected = set()
                for t in itertools.product("AB", repeat=len(x)):
                    full = letters(y + x, p + t)
                    if not full:
                        continue
                    legal = fits(full, x, y)
                    self.assertEqual(not conflicts(x, y, full), legal)
                    if legal:
                        expected.add("".join(t))
                self.assertEqual(v, expected)
