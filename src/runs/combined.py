import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from pathlib import Path

from catalog import variants as printed
from catalog import write
from copied import conflicts, letters
from grammar import expressions, numbers
from whole import repeated, variants


@cache
def ordinary(term):
    if term.kind in {"singular", "fraction", "decimal"}:
        return True
    prefix = term.phrase.removesuffix(" RADIANS")
    if term.kind == "integer":
        return prefix in numbers()[:7]
    if term.kind == "mixed":
        value, part = prefix.split(" AND A ")
        return value in numbers()[1:6] or value == "SIX" and part == "QUARTER"
    raise ValueError("Unknown wording")


def forms(width):
    for a, d, link in product(expressions(0), expressions(1), ("AND", "PLUS")):
        if abs(len(a.text + d.text + link) - width) > 1:
            continue
        for l, r in ((a, d), (d, a)):
            yield l, r, link, ordinary(a)


def markers(left, right, v):
    (f, u), (g, w) = (t.phrase.rsplit(" ", 1) for t in (left, right))
    f, g = f.replace(" ", ""), g.replace(" ", "")

    def seen(a, b):
        return a in v and b in v.split(a, 1)[1]

    return int(seen(u, w)), int(seen(f, g))


def inspect(x, z, catalog):
    pairs = repeated(z)
    data = defaultdict(list)
    for l, r, link, turn in catalog:
        phrase = f"{l.phrase} {link} {r.phrase}"
        for v, a, i in variants(phrase.replace(" ", ""), pairs, len(z)):
            data[v].append((phrase, a, i, turn, l, r))
    for v, paths in sorted(data.items()):
        k = letters(z, v)
        if k is None:
            raise ValueError("Bad repeat filter")
        legal = not conflicts("", z, k)
        admit = legal and not conflicts(x, z, k)
        if admit and len(set(v)) + len(set(x) - set(z)) > 26:
            raise ValueError("Spare letter bound failed")
        mask = "".join(k.get(c, "?") for c in x)
        simple = len({k[c] for c in set(x) & set(z)}) == len(set(x) & set(z))
        yield v, paths, legal, admit, mask, simple


def collect(data, out):
    _, x, y = next(printed(data / "raw"))
    catalog = list(forms(len(y) - 1))
    cases = []
    paths = []
    sizes = []
    for j in range(len(y)):
        z = y[:j] + y[j + 1 :]
        stats = Counter()
        for v, hist, legal, admit, mask, simple in inspect(x, z, catalog):
            stats["paths"] += len(hist)
            stats["raw"] += 1
            stats["y"] += legal
            if not admit:
                continue
            stats["joint"] += 1
            stats["simple"] += simple
            number = len(cases) + 1
            cases.append((number, j + 1, z, v, mask, int(simple)))
            for phrase, action, i, turn, l, r in hist:
                paths.append((number, phrase, action, i, int(turn), *markers(l, r, v)))
        sizes.append((j + 1, y[j], *(stats[n] for n in ("paths", "raw", "y", "joint", "simple"))))
    out.mkdir(exist_ok=True, parents=True)
    write(out / "sizes.tsv", "site removed paths spellings rotatingY joint simple", sizes)
    write(out / "cases.tsv", "id site signs y mask simple", cases)
    write(out / "paths.tsv", "id phrase action position turn units prefixes", paths)


if __name__ == "__main__":
    collect(*map(Path, sys.argv[1:]))
