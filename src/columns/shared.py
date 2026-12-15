from collections import Counter
from itertools import permutations
from math import prod, perm
from string import ascii_uppercase

from src.infill.constraints import raw
from .copy import Grid, convolve, groups, permanent


def independent(word, grid, fixed):
    result = Counter({0: 1})
    for labels in groups(word):
        available = [letter for letter in labels if letter not in fixed]
        scores = [[sum(new in grid.columns[i % len(grid.columns)] for i, c in enumerate(word) if c == old)
                   for new in available] for old in available]
        result = convolve(result, permanent(scores))
    return result


def clean_score(word, grid, fixed):
    width = len(grid.columns)
    score = sum(c not in fixed and c in grid.columns[i % width] for i, c in enumerate(word))
    alternative = independent(word, grid, fixed)
    total = sum(alternative.values())
    mean = sum(s * n for s, n in alternative.items()) / total
    hits = sum(n for s, n in alternative.items() if s >= score)
    return score, f"{mean:.9g}", hits, total, f"{hits/total:.9g}"


def shared_count(long, grid, shared):
    totals = []
    hits = []
    width = len(grid.columns)
    for labels in groups(long):
        same = [c for c in labels if c in shared]
        slots = [i for i, c in enumerate(long) if c in labels]
        if same and len(slots) != len(labels):
            raise ValueError("Expected singleton shared signs")
        totals.append(perm(len(slots), len(same)))
        hits.append(sum(all(c in grid.columns[i % width] for i, c in zip(positions, same))
                        for positions in permutations(slots, len(same))))
    return prod(hits), prod(totals)


def capitals(text):
    word = raw(32)
    xs = raw(13)
    grid = Grid.of(text)
    locations = [i for i, c in enumerate(word) if c in ascii_uppercase and word.count(c) == 1]
    keys = "".join(sorted(set(xs).intersection(word, ascii_uppercase)))
    matches = []
    spacing_hits = []
    for placement in permutations(locations, len(keys)):
        sites = dict(zip(keys, placement, strict=True))
        hits = all(c in grid.columns[i % 17] for c, i in sites.items())
        if hits:
            matches.append(placement)
        p = sites | {c: word.index(c) for c in set(xs).intersection(word) - set(keys)}
        common = [j for j in (1, 2)
                  if any(a in p and b in p and p[b] - p[a] == j for a, b in zip(xs, xs[j:]))]
        if len(common) == 2:
            spacing_hits.append(("".join(word[i] for i in placement), int(hits)))
    return len(matches), ",".join(f"{key}={n}" for key, n in spacing_hits)


def report():
    long, short = raw(32), raw(13)
    shared = set(long) & set(short)
    print("source", "shared", "observed", "all_shared", "total", "capital_hits", "spacings",
          "remaining", "mean", "ge", "permutations", "fraction", sep="\t")
    for label, text in (("z408", raw(408)), ("body", raw(408)[:390]), ("z340", raw(340))):
        grid = Grid.of(text)
        possible = shared.intersection(text)
        seen = sum(c in grid.columns[long.index(c) % 17] for c in possible)
        print(label, "".join(sorted(possible)), seen, *shared_count(long, grid, possible),
              *capitals(text), *clean_score(long, grid, shared), sep="\t")


if __name__ == "__main__":
    report()
