import csv
from argparse import ArgumentParser
from collections import Counter
from math import gcd, perm, prod
from pathlib import Path
from string import ascii_uppercase

from .support import SIGNS, SHORT, bind, classes, coherent, compatible, complete, fiber, layouts, partitions, rings, subsets


def table(path):
    with path.open() as f:
        yield from csv.DictReader(f, delimiter="\t")


def mix(base, extra, n):
    a, b = base.total(), n * extra.total()
    factor = gcd(a, b)
    return Counter({w: base[w] * (b//factor) + extra[w] * (a//factor) for w in base.keys() | extra.keys()})


def vocabularies(inputs, terms):
    books = Counter(ascii_uppercase)
    with (inputs/"general-words.txt").open() as f:
        for i, line in enumerate(f):
            if i % 97:
                books.update(line.split())
    yield "book", books
    period, writer = Counter(), Counter()
    with terms.open() as f:
        for line in f:
            word, modern, early = line.split()
            period[word] = int(modern)
            writer[word] = int(early)
    modern = mix(books, +period, 4)
    yield "contemporary", modern
    yield "writer", mix(modern, +writer, 3)


class Model:
    def __init__(self, words):
        self.total = words.total()
        self.forms = {(False, False): words}
        self.known = {}
        start, end, inside = Counter(), Counter(), Counter()
        for w, n in words.items():
            for j in range(1, min(12, len(w))+1):
                start[w[:j]] += n
                end[w[-j:]] += n
            for j in range(len(w)-12):
                inside[w[j:j+13]] += n
        self.forms[True, False] = end
        self.forms[False, True] = start
        self.forms[True, True] = inside

    def score(self, text, mode):
        key = (text, *mode)
        if key not in self.known:
            f = self.forms[mode]
            same = f[text]
            different = sum(f[text[:j]+c+text[j+1:]] for j, old in enumerate(text) for c in ascii_uppercase if old != c)
            scale = self.total**(len(text)-1)
            self.known[key] = same*scale, different*scale
        return self.known[key]

    def mass(self, text, clipped):
        data = [(1, 0)]
        for j in range(1, len(text)+1):
            same, changed = 0, 0
            for i, (a, b) in enumerate(data):
                u, v = self.score(text[i:j], (clipped and not i, clipped and j == len(text)))
                same += a*u
                changed += a*v + b*u
            data.append((same, changed))
        return data[-1]

    def path(self, segments, clipped):
        return self.total**(13-len(segments)) * prod(
            self.forms[clipped and j == 0, clipped and j+1 == len(segments)][w]
            for j, w in enumerate(segments)
        )


def short_only(group):
    return next(rings("".join(s for s in SHORT if s in group), ""), None) is not None


def sizes():
    for name, test in [("direct", lambda g: True), ("isolated", short_only), ("common", compatible)]:
        possible = [g for g in subsets(SIGNS) if test(g)]
        yield (name, 0, 0), sum(perm(26, len(row)) for row in partitions(SIGNS, possible))
    counts = Counter()
    for record in classes():
        counts["union", 0, 0] += record.count
        for p in record.support:
            counts["placement", *p] += record.count
    yield from counts.items()


def legal(text, region, marks):
    k = bind(zip(SHORT, text, strict=True))
    if k is None:
        return False
    match region:
        case ("direct", 0, 0):
            return True
        case ("isolated", 0, 0):
            return all(short_only(fiber(k, c)) for c in set(k.values()))
        case ("common", 0, 0):
            return coherent(k) and complete(text, {}) is not None
        case ("union", 0, 0):
            return any(complete(text, m) is not None for m in marks.values())
        case ("placement", r, i):
            return complete(text, marks[r, i]) is not None
        case _:
            return False


def verify(model, row, marks):
    region = row["domain"], int(row["radians"]), int(row["inches"])
    clip = row["boundary"] == "clipped"
    noisy = row["model"] == "spelling"
    text = row["reading"]
    if not legal(text, region, marks):
        raise ValueError(("Ineligible reading", text, region))
    a, b = model.mass(text, clip)
    segments = row["segments"].split()
    edits = sum(x != y for x, y in zip(text, "".join(segments), strict=True))
    count = model.path(segments, clip)
    path = count*325 if noisy and not edits else count
    score = a*325+b if noisy else a
    if edits > noisy or int(row["chosen"]) != score or int(row["path"]) != path:
        raise ValueError(("Divergent scores", text, region))
    return (*region, row["boundary"], row["model"]), int(row["readings"])


def verify_optimum(model, previous, row, marks):
    for k in ("domain", "radians", "inches", "boundary", "model"):
        if previous[k] != row[k]:
            raise ValueError("Wrong optimum domain")
    region = row["domain"], int(row["radians"]), int(row["inches"])
    target = row["reading"]
    if not legal(target, region, marks):
        raise ValueError(("Ineligible optimum", target, region))
    a, b = model.mass(target, row["boundary"] == "clipped")
    score = a*325+b if row["model"] == "spelling" else a
    floor = int(row["floor"])
    if score != int(row["maximum"]) or int(previous["chosen"]) != floor or not floor <= score <= int(previous["total"]):
        raise ValueError("Incorrect optimum score")
    higher = int(row["better"])
    peak = int(row["top_ties"])
    ties = int(row["at_floor"])
    if peak < 1 or ties < 1 or (peak > higher if score > floor else (higher or ties != peak)):
        raise ValueError("Inconsistent ranks")


def audit(options):
    marks = dict(layouts())
    expected = {(*p, b, m): n for p, n in sizes() for b in ["clipped", "whole"] for m in ["literal", "spelling"]}
    for name, words in vocabularies(options.inputs, options.terms):
        model = Model(words)
        results = list(table(options.results/(name+".tsv")))
        checks = [verify(model, row, marks) for row in results]
        if len(checks) != len(expected) or dict(checks) != expected:
            raise ValueError("Coverage mismatch")
        if options.optima:
            for original, entry in zip(results, table(options.optima/(name+"-best.tsv")), strict=True):
                verify_optimum(model, original, entry, marks)
        print(name, len(checks), "verified", flush=True)
        del model


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("terms", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("--optima", type=Path)
    audit(parser.parse_args())
