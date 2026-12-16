import sys
from collections import Counter
from itertools import product
from pathlib import Path
from string import ascii_uppercase

from catalog import write
from complete import Frame

angle = "RADIANS"
distance = "INCHES"


def changes(word):
    for i, c in enumerate(word):
        before, after = word[:i], word[i + 1 :]
        if not i or word[i - 1] != c:
            yield "deletion", i + 1, before + after
        if after and after[0] != c:
            yield "swap", i + 1, before + after[0] + c + after[1:]
        for b in ascii_uppercase:
            if b != c:
                yield "substitution", i + 1, before + b + after
                yield "insertion", i + 1, before + b + c + after
    for b in ascii_uppercase:
        yield "insertion", len(word) + 1, word + b


def variants():
    yield "exact", "-", 0, angle, distance
    for kind, pos, w in changes(angle):
        yield kind, angle, pos, w, distance
    for kind, pos, w in changes(distance):
        yield kind, distance, pos, angle, w


def locations(r, a):
    for i, j in product(range(33 - len(r)), range(33 - len(a))):
        if i + len(r) <= j or j + len(a) <= i:
            yield i, j


def candidates(f):
    for kind, source, pos, r, a in variants():
        for i, j in locations(r, a):
            pins = f.pin((*enumerate(r, i), *enumerate(a, j)))
            if pins is not None:
                yield (kind, source, pos, r, a, i + 1, j + 1), pins


def show(values):
    return "".join(sorted(values))


def run(f, pad):
    n = f.layout.size
    total, first = f.summary({})
    yield pad, n, "empty", "-", 0, "-", "-", 0, 0, total, 0, "-", "-", "-", *f.read(first)
    for info, pins in candidates(f):
        complete = list(f.branches(pins))
        if not complete:
            continue
        count = sum(b.count for b in complete)
        first = f.read(complete[0])
        _, _, _, r, a, i, j = info
        if first[1][i - 1 : i - 1 + len(r)] != r or first[1][j - 1 : j - 1 + len(a)] != a:
            raise ArithmeticError("Lost unit letters")
        triples = Counter()
        for b in complete:
            c, o, m = (b.fixed[s] for s in "AO9")
            triples[c, o, m] += b.count
        sets = [show({v[i] for v in triples}) for i in range(3)]
        yield pad, n, *info, count, len(triples), *sets, *first


def collect(data, dest, pad, n):
    frame = Frame.load(data, pad, n)
    dest.mkdir(parents=True, exist_ok=True)
    write(
        dest / f"words-{pad}-{n}.tsv",
        "pad width operation source position angle distance angle_start distance_start readings triples C O nine X Y",
        run(frame, pad),
    )


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
