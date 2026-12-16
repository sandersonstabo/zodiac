import csv
import sys
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

from census import first, keep, save, sources
from chain import inversions, predict


def turned(word):
    return "".join(word[~(i // 2)] if i % 2 == 0 else word[i // 2] for i in range(len(word)))


def aligned(signs, columns, size):
    for rotation in range(size):
        for subset in combinations(signs, 4):
            assignment = {(columns[signs[c]] + rotation) % size: c for c in subset}
            if len(assignment) == len(subset):
                yield assignment


def completions(reference, given, fillings):
    free = tuple(j for j in range(len(reference)) if j not in given)
    counts = Counter(reference)
    counts.subtract(given.values())
    key = "".join(sorted(counts.elements()))
    if len(key) != len(free):
        return
    if key not in fillings:
        fillings[key] = tuple(set(permutations(key)))
    base = [""] * len(reference)
    for i, c in given.items():
        base[i] = c
    for fill in fillings[key]:
        for j, c in zip(free, fill, strict=True):
            base[j] = c
        yield "".join(base)


def obeys(x, loc):
    mark = "".join(sorted(loc, key=loc.get))
    for d in [1, 2]:
        if not any(loc.get(x[i + d], -100) - loc.get(x[i], 100) == d for i in range(len(x) - d)):
            return False
    first_order = "".join(dict.fromkeys(x))
    visible = "".join(c for c in first_order if c in loc)
    return turned(visible) == mark and "".join(c for c in turned(first_order) if c in loc) == mark


def possible_inputs(x, loc, columns):
    fillings = {}
    for given in aligned(loc, columns, len(x)):
        for candidate in completions(x, given, fillings):
            if obeys(candidate, loc):
                yield candidate


def mark_rotations(x, marks, columns):
    shifts = Counter()
    for c, i in marks.items():
        if x.count(c) != 1:
            raise ValueError("Expected unique mark")
        shifts[(x.index(c) - columns[i]) % len(x)] += 1
    return shifts


def positions(x, marks, columns, pool):
    capitals = set(x) & set("ABCDEFGHIJKLMNOPQRSTUVWXYZ")
    for r, amount in mark_rotations(x, marks, columns).items():
        labels = {i: x[(columns[i] + r) % len(x)] for i in pool}
        matches = [i for i in pool if labels[i] in capitals]
        for picked in combinations(matches, 4 - amount):
            forced = {labels[i]: i for i in picked}
            if len(forced) != len(picked):
                continue
            if len(forced) == 3:
                yield marks | forced
                continue
            for i in pool:
                if i in picked:
                    continue
                for c in capitals - forced.keys():
                    yield marks | forced | {c: i}


def valid(x, marks, columns, pool):
    return {tuple(sorted(loc.items())) for loc in positions(x, marks, columns, pool) if obeys(x, loc)}


def span(loc):
    cols = [i % 17 for _, i in loc]
    return max(cols) - min(cols) + 1


def mask(reference, y):
    columns = {i: n % 13 for n, i in enumerate(i for i, c in enumerate(y) if y.count(c) == 1)}
    pool = [i for i in columns if y[i].isupper()]
    loc = {c: y.index(c) for c in set(reference) & set(y)}
    marks = {c: i for c, i in loc.items() if not c.isupper()}
    if len(loc) != 5 or not set(loc.values()) <= columns.keys() or len(marks) != 2 or len(pool) != 15:
        raise ValueError("Incompatible mask")
    return loc, marks, columns, pool


def analyze(base, folder):
    raw, _, _ = sources(base)
    ref = raw["z13"]
    loc, marks, columns, pool = mask(ref, raw["z32"])
    previous = first(raw["z340"])
    old = {c for c in loc if all(c in s for s in raw.values())}
    target = tuple(sorted(loc.items()))
    inputs = set(possible_inputs(ref, loc, columns))
    tallies = Counter()
    rows = [
        (
            "x",
            "actual",
            "special",
            "triple",
            "classes",
            "coincide",
            "survive",
            "narrow",
            "incoming",
            "restricted",
            "powers",
            "sites",
        )
    ]
    for x in sorted(inputs):
        choices = valid(x, marks, columns, pool)
        if target not in choices:
            raise ValueError("Incomplete recovery")
        p = first(x)
        order = keep(p, set(previous))
        full = inversions(order, predict(previous, p, True))
        reduced = inversions(order, predict(previous, p, False))
        sites = tuple(sorted(x.index(c) + 1 for c in old))
        groups = (
            int(all(x.index(c) == ref.index(c) for c in marks)),
            int(all((a == "0") == (b == "0") for a, b in zip(x, ref, strict=True))),
            int(all(x.count(a) == ref.count(b) for a, b in zip(x, ref, strict=True))),
            int(len(mark_rotations(x, marks, columns)) == 1),
        )
        n = sum(span(value) <= 5 for value in choices)
        tallies[0, *groups, len(choices)] += 1
        tallies[1, *groups, n] += 1
        rows.append(
            (
                x,
                int(x == ref),
                *groups,
                len(choices),
                n,
                full,
                reduced,
                int(sites == (1, 2, 4, 8)),
                ",".join(map(str, sites)),
            )
        )
    with (folder / "shuffled.tsv").open() as stream:
        forward = Counter()
        for row in csv.reader(stream, delimiter="\t"):
            if row[0] != "width":
                forward[tuple(map(int, row[:6]))] += int(row[7])
    if tallies != forward or ref not in inputs:
        raise ValueError((tallies - forward, forward - tallies))
    save(folder / "inverse.tsv", rows)


if __name__ == "__main__":
    analyze(Path(sys.argv[1]), Path(sys.argv[2]))
