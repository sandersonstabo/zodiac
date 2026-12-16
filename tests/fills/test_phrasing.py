from random import Random
from unittest import TestCase

from src.fills.phrasing import framed


class FrameTests(TestCase):
    def test_fixed_words_and_cue(self):
        rng = Random(84)
        words = rng.choices([b"A", b"BB", b"XYZ", b"WARM"], k=5000)
        hits = []
        for i in range(len(words)):
            for j in range(i + 1, min(len(words) - 2, i + 4)):
                if len(b"".join(words[i:j])) != 3 or len(words[j]) != 3:
                    continue
                for k in range(j + 2, min(len(words), j + 6)):
                    if len(b"".join(words[j + 1:k])) == 4 and len(words[k]) == 3:
                        cue = words[i - 1].decode() if i else "-"
                        hits.append((i + 1, cue, b"".join(words[i:k + 1]).decode()))
        self.assertEqual(list(framed(words)), hits)
