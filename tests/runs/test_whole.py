import random
import unittest
from string import ascii_uppercase

from whole import variants


def direct(text):
    if len(text) == 32:
        yield text
    for i in range(len(text) + 1):
        if len(text) == 31:
            for c in ascii_uppercase:
                yield text[:i] + c + text[i:]
        elif len(text) == 33 and i < 33:
            yield text[:i] + text[i + 1 :]
        elif len(text) == 32 and i < 32:
            for c in ascii_uppercase:
                yield text[:i] + c + text[i + 1 :]
            if i < 31:
                yield text[:i] + text[i + 1] + text[i] + text[i + 2 :]


class Spelling(unittest.TestCase):
    def test_endpoint_shortcut_preserves_all_spellings(self):
        rng = random.Random(230776)
        for _ in range(18):
            p, q, r, s, t, u = rng.sample(range(32), 6)
            pairs = ((p, q), (r, s), (t, u))
            chars = rng.choices("ABBCC", k=32)
            for i, j in pairs:
                chars[j] = chars[i]
            w = "".join(chars)
            a = rng.randrange(31)
            for text in (
                w,
                w[:p] + "X" + w[p + 1 :],
                w[:a] + w[a + 1] + w[a] + w[a + 2 :],
                w[:q] + w[q + 1 :],
                w[:s] + "A" + w[s:],
                w[:a] + w[a + 1 :],
            ):
                expected = {y for y in direct(text) if all(y[i] == y[j] for i, j in pairs)}
                got = [y for y, _, _ in variants(text, pairs)]
                self.assertCountEqual(got, expected, (text, pairs))
