import sys
from collections import Counter
from functools import cache
from itertools import combinations, pairwise
from math import prod
from pathlib import Path

from catalog import write
from families import pin
from projected import compact, projected, sequence
from unrestricted import units


def columns(pattern):
    return tuple((pattern >> (26 * i)) & ((1 << 26) - 1) for i in range(len(sequence)))


def valid(pattern):
    return all(columns(pattern))


@cache
def injective(sets):
    if not all(sets):
        return 0
    if all(a & b == a for a, b in pairwise(sets)):
        return prod(max(0, m.bit_count() - i) for i, m in enumerate(sets))
    choices = sets[0]
    total = 0
    while choices:
        bit = choices & -choices
        rest = tuple(sorted((v & ~bit for v in sets[1:]), key=int.bit_count))
        total += injective(rest)
        choices ^= bit
    return total


def union_count(products):
    coefficients = Counter()
    for box in compact(set(products)):
        delta = Counter({box: 1})
        for pattern, weight in coefficients.items():
            overlap = pattern & box
            if valid(overlap):
                delta[overlap] -= weight
        for key, weight in delta.items():
            coefficients[key] += weight
            if coefficients[key] == 0:
                del coefficients[key]
    return sum(
        weight * injective(tuple(sorted(columns(box), key=int.bit_count))) for box, weight in coefficients.items()
    )


def bind(frame, fixed, spans):
    result = fixed.copy()
    for i, word in spans:
        if not 0 <= i <= len(frame.layout.x) - len(word):
            raise ValueError("Fragment outside X")
        for s, a in zip(frame.layout.x[i : i + len(word)], word, strict=True):
            if result.setdefault(s, a) != a:
                return None
    local = [result[s] for s in frame.local if s in result]
    if len(set(local)) != len(local):
        return None
    return result


def frequencies(f, fixed, spans):
    assigned = bind(f, fixed, spans)
    if assigned is None:
        return 0, 0
    count, example = f.summary(assigned)
    shorts = union_count(projected(f, assigned))
    if not 0 <= shorts <= count or bool(shorts) != bool(count):
        raise ArithmeticError("Inconsistent projection")
    if example:
        x, _ = f.read(example)
        if not all(x.startswith(word, i) for i, word in spans):
            raise ArithmeticError("Missing fragment")
    return shorts, count


def occurrences(f, fixed, word, given=()):
    hits = []
    totals = Counter()
    for i in range(len(f.layout.x) - len(word) + 1):
        counts = frequencies(f, fixed, (*given, (i, word)))
        if counts[1]:
            hits.append((i, word))
        totals.update(dict(enumerate(counts)))
        yield i + 1, *counts
    for a, b in combinations(hits, 2):
        if frequencies(f, fixed, (*given, a, b))[1]:
            raise ValueError("Overlapping events require inclusion and exclusion")
    yield "any", totals[0], totals[1]


def census(data, path):
    for key, (f, row) in units(data, path, 0, 5):
        fixed = pin(f, row)
        for prefix in ("", "OVERA"):
            given = ((0, prefix),)
            all_x, all_xy = frequencies(f, fixed, given)
            if not prefix and all_xy != int(row["readings"]):
                raise ArithmeticError("Incomplete population")
            for start, x, xy in occurrences(f, fixed, "NAME", given):
                yield key, prefix or "-", start, all_x, all_xy, x, xy


if __name__ == "__main__":
    data, path, output = map(Path, sys.argv[1:])
    write(output, "id prefix start all_x all_xy name_x name_xy", census(data, path))
