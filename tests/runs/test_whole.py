import random
import unittest
from string import ascii_uppercase

from whole import variants


def direct(text, width):
    if len(text) == width:
        yield text
    for i in range(len(text) + 1):
        if len(text) == width - 1:
            for c in ascii_uppercase:
                yield text[:i] + c + text[i:]
        elif len(text) == width + 1 and i < len(text):
            yield text[:i] + text[i + 1 :]
        elif len(text) == width and i < len(text):
            for c in ascii_uppercase:
                yield text[:i] + c + text[i + 1 :]
            if i + 1 < len(text):
                yield text[:i] + text[i + 1] + text[i] + text[i + 2 :]


class Spelling(unittest.TestCase):
    def test_endpoint_shortcut_preserves_all_spellings(self):
        rng = random.Random(230776)
        for width in (32, 31, 9) * 12:
            p, q, r, s, t, u = rng.sample(range(width), 6)
            pairs = ((p, q), (r, s), (t, u))[: rng.choice((2, 3))]
            chars = rng.choices("ABBCC", k=width)
            for i, j in pairs:
                chars[j] = chars[i]
            w = "".join(chars)
            a = rng.randrange(width - 1)
            for text in (
                w,
                w[:p] + "X" + w[p + 1 :],
                w[:a] + w[a + 1] + w[a] + w[a + 2 :],
                w[:q] + w[q + 1 :],
                w[:s] + "A" + w[s:],
                w[:a] + w[a + 1 :],
            ):
                expected = {y for y in direct(text, width) if all(y[i] == y[j] for i, j in pairs)}
                got = [y for y, _, _ in variants(text, pairs, width)]
                self.assertCountEqual(got, expected, (text, pairs))
