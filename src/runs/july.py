import math
import random
import sys
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path

from catalog import write

pattern = (0, 8, 25, 1, 31, 5, 13, 7, 9, 26, 27, 28, 29)
seed = 379054616
samples = 200_000


def symmetric(weights, n):
    row = [1] + [0] * n
    for w in weights:
        for i in range(n, 0, -1):
            row[i] += w * row[i - 1]
    return row[n]


@cache
def residual(hist, remaining):
    return math.factorial(remaining) * symmetric(hist, remaining)


@cache
def count(hist, remaining=6):
    counts = list(hist)
    total = 0
    for i, m in enumerate(counts):
        if m < 3:
            continue
        counts[i] -= 3
        for j, n in enumerate(counts):
            if n < 2:
                continue
            counts[j] -= 2
            for k, q in enumerate(counts):
                if q < 2:
                    continue
                counts[k] -= 2
                tail = tuple(sorted(x for o, x in enumerate(counts) if o != i and x))
                total += math.perm(m, 3) * math.perm(n, 2) * math.perm(q, 2) * residual(tail, remaining)
                counts[k] += 2
            counts[j] += 2
        counts[i] += 3
    return total


def matches(text, p=pattern):
    a, b, c, u, v, o, h, *r = p
    return (
        text[a] == text[b] == text[c]
        and text[u] == text[v]
        and text[o] == text[h]
        and len({text[i] for i in (a, *r)}) == len(r) + 1
    )


def labels(name):
    if name == "mikado":
        return ("play",)
    if name in ("z340", "z408"):
        return ("author", "solved", name)
    if name.startswith(("1969", "197")):
        return ("author", "letters", "july") if name == "1970-07-26-chronicle" else ("author", "letters")
    return ()


class Windows:
    def __init__(self, texts):
        self.windows = []
        self.spans = Counter()
        self.masks = Counter()
        self.weights = Counter()
        self.observed = Counter()
        self.hits = []
        for doc, text in texts:
            groups = labels(doc)
            if not groups:
                continue
            size = max(len(text) - 31, 0)
            mask = ((1 << size) - 1) << len(self.windows)
            for g in groups:
                self.spans[g] += size
                self.masks[g] |= mask
            for i in range(size):
                word = text[i : i + 32]
                self.windows.append(word)
                ways = count(tuple(sorted(Counter(word).values())))
                passed = matches(word)
                if passed:
                    self.hits.append((doc, i + 1, word))
                for g in groups:
                    self.weights[g] += ways
                    self.observed[g] += passed
        self.equal = {}
        slots = (len(self.windows) + 7) // 8
        for i, j in combinations(range(32), 2):
            bits = bytearray(slots)
            for row, word in enumerate(self.windows):
                if word[i] == word[j]:
                    bits[row // 8] |= 1 << (row % 8)
            self.equal[i, j] = self.equal[j, i] = int.from_bytes(bits, "little")

    def locate(self, p):
        a, b, c, i, j, k, l, *tail = p
        result = self.equal[a, b] & self.equal[a, c] & self.equal[i, j] & self.equal[k, l]
        if result:
            for pair in combinations((a, *tail), 2):
                result &= ~self.equal[pair]
                if not result:
                    break
        return result

    def sample(self, n, random_seed):
        rng = random.Random(random_seed)
        observed = self.locate(pattern)
        hist = {g: Counter() for g in self.masks}
        for _ in range(n):
            hit = self.locate(rng.sample(range(32), len(pattern)))
            for g, mask in self.masks.items():
                hist[g][(hit & mask).bit_count()] += 1
        for g, mask in self.masks.items():
            actual = (observed & mask).bit_count()
            if actual != self.observed[g]:
                raise ArithmeticError("Loss of matches in bit sets")
            at_least = sum(m for x, m in hist[g].items() if x >= actual)
            some = n - hist[g][0]
            avg = sum(x * m for x, m in hist[g].items()) / n
            squared = sum((x - avg) ** 2 * m for x, m in hist[g].items()) / (n - 1)
            yield (
                g,
                self.spans[g],
                actual,
                self.weights[g],
                math.perm(32, len(pattern)),
                self.weights[g] / math.perm(32, len(pattern)),
                random_seed,
                n,
                avg,
                (squared / n) ** 0.5,
                some,
                at_least,
                some / n,
                ((some / n) * (1 - some / n) / (n - 1)) ** 0.5,
            )


def analyze(source, output):
    data = []
    with source.open() as file:
        for line in file:
            doc, raw = line.rstrip().split("\t")
            data.append((doc, raw.replace(" ", "")))
    windows = Windows(data)
    write(output / "july-matches.tsv", "document start observed", windows.hits)
    write(
        output / "july.tsv",
        "pool trials hits favorable denominator expected seed draws mean se ones at_least share share_se",
        windows.sample(samples, seed),
    )


if __name__ == "__main__":
    analyze(*(Path(p) for p in sys.argv[1:]))
