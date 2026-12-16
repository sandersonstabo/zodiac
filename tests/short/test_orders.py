from unittest import TestCase

from src.short.orders import printed_text, routes
from src.short.support import SHORT


class Recovery(TestCase):
    def test_routes_and_repeated_letters(self):
        key = dict(zip(dict.fromkeys(SHORT), "ABCDEFGH", strict=True))
        original = "".join(key[s] for s in SHORT)
        for _, _, _, permutation in routes():
            signs = "".join(SHORT[i] for i in permutation)
            text = "".join(original[i] for i in permutation)
            self.assertEqual(printed_text(signs, text), original)
            with self.assertRaises(ValueError):
                index = signs.index("0")
                printed_text(signs, text[:index] + "X" + text[index+1:])
