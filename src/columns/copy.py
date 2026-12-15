from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import permutations, product
from math import factorial
from string import ascii_uppercase

from src.infill.constraints import raw


@dataclass(frozen=True)
class Grid:
    texts: tuple[str, ...]
    columns: tuple[frozenset[str], ...]

    @staticmethod
    def of(*sources, width=17):
        cols = tuple(frozenset("".join(text[c::width] for text in sources)) for c in range(width))
        return Grid(sources, cols)

    def matches(self, word, offset):
        return sum(c in self.columns[(offset + i) % len(self.columns)] for i, c in enumerate(word))

    def longest(self, word, offset):
        best = 0
        for i, c in enumerate(word):
            col = (offset + i) % len(self.columns)
            for text in self.texts:
                for j in range(col, len(text), len(self.columns)):
                    if text[j] != c:
                        continue
                    n = 1
                    while i + n < len(word) and j + n < len(text) and text[j + n] == word[i + n]:
                        n += 1
                    best = max(best, n)
        return best


def groups(word):
    slots = defaultdict(list)
    for c, n in Counter(word).items():
        slots[n, c in ascii_uppercase].append(c)
    return list(slots.values())


def convolve(left, right):
    result = Counter()
    for x, a in left.items():
        for y, b in right.items():
            result[x + y] += a * b
    return result


def permanent(weights):
    n = len(weights)
    if any(len(row) != n or any(x < 0 for x in row) for row in weights):
        raise ValueError("Expected a square array of nonnegative integer weights")
    base = factorial(n) + 1
    powers = [[base ** x for x in line] for line in weights]
    states = [0] * (1 << n)
    states[0] = 1
    for mask, ways in enumerate(states):
        pos = mask.bit_count()
        if pos == n:
            break
        pending = (len(states) - 1) ^ mask
        while pending:
            bit = pending & -pending
            states[mask | bit] += powers[pos][bit.bit_length() - 1] * ways
            pending ^= bit
    value = states[-1]
    scores = Counter()
    position = 0
    while value:
        value, amount = divmod(value, base)
        if amount:
            scores[position] = amount
        position += 1
    if sum(scores.values()) != factorial(n):
        raise ArithmeticError("Label permutations were lost")
    return scores


def histogram(word, grid, offset):
    result = Counter({0: 1})
    for labels in groups(word):
        weights = [
            [sum(new in grid.columns[(i + offset) % len(grid.columns)] for i, c in enumerate(word)
                 if c == old) for new in labels]
            for old in labels
        ]
        result = convolve(result, permanent(weights))
    return result


def relabelings(word):
    boxes = groups(word)
    for rows in product(*(permutations(labels) for labels in boxes)):
        key = {c: d for old, new in zip(boxes, rows, strict=True) for c, d in zip(old, new, strict=True)}
        yield "".join(key[c] for c in word)


def aligned(word, grid, offsets):
    if len(offsets) == 1:
        return histogram(word, grid, offsets[0])
    return Counter(max(grid.matches(text, k) for k in offsets) for text in relabelings(word))


def report(subject, reference, word, grid, offsets):
    lengths = [grid.longest(word, i) for i in offsets]
    counts = [grid.matches(word, i) for i in offsets]
    actual = max(counts)
    dist = aligned(word, grid, offsets)
    total = sum(dist.values())
    hits = sum(n for k, n in dist.items() if k >= actual)
    mean = sum(k * n for k, n in dist.items()) / total
    print(subject, reference, ",".join(map(str, offsets)), ",".join(map(str, counts)),
          ",".join(map(str, lengths)), actual, f"{mean:.6f}", hits, total, f"{hits / total:.9g}",
          ",".join(f"{k}={dist[k]}" for k in sorted(dist)), sep="\t")


def shifts(subject, reference, word, grid):
    return [subject, reference, *(grid.matches(word, i) for i in range(len(grid.columns)))]


def grids():
    full, later = raw(408), raw(340)
    return [("z408", Grid.of(full)), ("z340", Grid.of(later)), ("both", Grid.of(full, later))]


def run():
    print("target", "grid", "offsets", "matches", "runs", "best", "mean", "ge", "total",
          "fraction", "distribution", sep="\t")
    src = raw(408)
    report("tail", "body", src[390:], Grid.of(src[:390]), [390 % 17])
    for name, grid in grids():
        report("z13", name, raw(13), grid, range(5))
        report("z32", name, raw(32), grid, [0])


def sensitivity():
    print("target", "grid", *range(17), sep="\t")
    for name, grid in grids():
        print(*shifts("z32", name, raw(32), grid), sep="\t")
    print(*shifts("z340", "z408", raw(340), Grid.of(raw(408))), sep="\t")
    print(*shifts("z408", "z340", raw(408), Grid.of(raw(340))), sep="\t")
    print(*shifts("tail", "body", raw(408)[390:], Grid.of(raw(408)[:390])), sep="\t")


if __name__ == "__main__":
    run()
