from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import chain, combinations
from math import perm
from string import ascii_uppercase

from src.infill.constraints import raw

SHORT = raw(13)
LONG = raw(32)
SIGNS = "".join(dict.fromkeys(SHORT))
WORDS = "RADIANS", "INCHES"
LABELS = "".join(dict.fromkeys("".join(WORDS)))
OTHER = "".join(c for c in ascii_uppercase if c not in LABELS)


def subsets(xs):
    for n in range(1, len(xs)+1):
        for group in combinations(xs, n):
            yield "".join(group)


def rings(left, right):
    width = len(set(left + right))
    if not width:
        yield ""
        return
    for start in range(width):
        data = chain(enumerate(left), enumerate(right, start))
        slots = {i % width: c for i, c in data}
        if len(set(slots.values())) != width:
            continue
        ring = "".join(slots[i] for i in range(width))
        if all(c == ring[i % width] for text, a in [(left, 0), (right, start)] for i, c in enumerate(text, a)):
            yield ring


@cache
def compatible(symbols):
    a, b = ("".join(c for c in code if c in symbols) for code in (SHORT, LONG))
    return next(rings(a, b), None) is not None


def bind(items):
    mapping = {}
    for sign, c in items:
        if mapping.setdefault(sign, c) != c:
            return None
    return mapping


def fiber(mapping, letter):
    return "".join(sign for sign, value in mapping.items() if value == letter)


def coherent(mapping):
    return all(compatible(fiber(mapping, letter)) for letter in set(mapping.values()))


def layouts():
    for r in range(26):
        for i in range(27):
            if i+6 > r and r+7 > i:
                continue
            marks = bind(zip(LONG[r:r+7]+LONG[i:i+6], "".join(WORDS), strict=True))
            if marks and coherent(marks):
                yield (r+1, i+1), marks


def partitions(remaining, groups):
    if not remaining:
        yield ()
        return
    for g in groups:
        if remaining[0] not in g or not set(g) <= set(remaining):
            continue
        suffix = "".join(c for c in remaining if c not in g)
        for tail in partitions(suffix, groups):
            yield (g, *tail)


def permits(marks, group, label):
    if any(s in SIGNS and ((v == label) != (s in group)) for s, v in marks.items()):
        return False
    return compatible(group+"".join(s for s, v in marks.items() if v == label and s not in SIGNS))


@dataclass(frozen=True)
class Class:
    support: tuple[tuple[int, int], ...]
    count: int
    witness: str


def classes():
    places = dict(layouts())
    groups = [g for g in subsets(SIGNS) if compatible(g)]
    masks = {
        (g, c): sum(1 << j for j, marks in enumerate(places.values()) if permits(marks, g, c))
        for g in groups for c in LABELS+"."
    }
    weights = Counter()
    witnesses = {}

    def visit(order, labels, taken, free, active):
        if len(order) == len(labels):
            weights[active] += perm(len(OTHER), free)
            if active not in witnesses:
                key = {s: c for g, c in zip(order, labels, strict=True) for s in g}
                witnesses[active] = "".join(key[s] for s in SHORT)
            return
        g = order[len(labels)]
        for j, c in enumerate(LABELS):
            so_far = active & masks[g, c]
            if so_far and not taken & (1 << j):
                visit(order, labels+c, taken | (1 << j), free, so_far)
        rest = active & masks[g, "."]
        if rest:
            visit(order, labels+OTHER[free], taken, free+1, rest)

    def priority(g):
        return g != "0", not any(SHORT.count(c) > 1 for c in g), -len(g)

    for parts in partitions(SIGNS, groups):
        visit(sorted(parts, key=priority), "", 0, 0, (1 << len(places))-1)
    for key in sorted(weights, key=lambda b: (b.bit_count(), b)):
        support = tuple(p for j, p in enumerate(places) if key & (1 << j))
        yield Class(support, weights[key], witnesses[key])


def complete(text, marks):
    if len(text) != 13 or not text.isascii() or not text.isalpha() or not text.isupper():
        raise ValueError("Expected thirteen capitals")
    key = bind(chain(zip(SHORT, text, strict=True), marks.items()))
    if not key:
        return None
    c, o, fresh = [k for k in ascii_uppercase if k not in key.values()][:3]
    fill = {"C": c, "O": o}
    for s in LONG:
        key.setdefault(s, fill.get(s, fresh))
    if not coherent(key):
        return None
    return "".join(key[s] for s in LONG)


def main():
    places = dict(layouts())
    print("number", "readings", "example", "placements", sep="\t")
    for row in classes():
        actual = tuple(p for p in places if complete(row.witness, places[p]) is not None)
        if actual != row.support:
            raise ValueError("Incorrect example")
        positions = " ".join(f"{r},{i}" for r, i in actual)
        print(len(actual), row.count, row.witness, positions, sep="\t")


if __name__ == "__main__":
    main()
