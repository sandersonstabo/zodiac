from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import chain
from math import perm
from pathlib import Path

from .audit import Model, table, vocabularies
from .support import LABELS, LONG, OTHER, SHORT, SIGNS, WORDS, bind, coherent, compatible, complete, fiber, partitions, permits, subsets


@dataclass(frozen=True)
class Variant:
    operation: str
    position: str
    pair: tuple[str, str]


def variants():
    yield Variant("exact", "none", WORDS)
    for op in ("replace", "omit", "insert", "swap"):
        for i, word in enumerate(WORDS):
            for j in range(len(word) - (op in {"insert", "swap"})):
                parts = list(WORDS)
                before, after = word[:j], word[j+1:]
                match op:
                    case "replace":
                        parts[i] = before+"."+after
                    case "omit":
                        parts[i] = before+after
                    case "insert":
                        parts[i] = before+word[j]+"."+after
                    case "swap":
                        parts[i] = before+after[0]+word[j]+after[1:]
                yield Variant(op, word[0]+str(j+1), tuple(parts))


def place(left, right):
    for r in range(len(LONG)-len(left)+1):
        for i in range(len(LONG)-len(right)+1):
            if i+len(right) > r and r+len(left) > i:
                continue
            pair = chain(zip(LONG[r:], left), zip(LONG[i:], right))
            marks = bind((s, c) for s, c in pair if c != ".")
            if marks and coherent(marks):
                yield marks


def earlier(groups):
    def key(g):
        return g != "0", not any(SHORT.count(s) > 1 for s in g), -len(g)
    return tuple(sorted(groups, key=key))


def repeats(group):
    return "".join(s for s in "AN0M" if s in group) or "-"


class Positions:
    def __init__(self):
        self.options = list(variants())
        self.groups = [g for g in subsets(SIGNS) if compatible(g)]
        places = []
        self.ranges = []
        for option in self.options:
            here = list(place(*option.pair))
            self.ranges.append(((1 << len(here))-1) << len(places))
            places.extend(here)
        self.places = places
        self.universe = (1 << len(places))-1
        self.masks = {
            (g, c): sum(1 << j for j, marks in enumerate(places) if permits(marks, g, c))
            for g in self.groups for c in LABELS+"."
        }

    def code(self, hits):
        return sum(1 << j for j, mask in enumerate(self.ranges) if mask & hits)

    @cache
    def profile(self, text):
        key = bind(zip(SHORT, text, strict=True))
        if not key or not coherent(key):
            raise ValueError(("Invalid short reading", text))
        bits = self.universe
        for c in set(text):
            bits &= self.masks[fiber(key, c), c if c in LABELS else "."]
        for mask in self.ranges:
            available = bits & mask
            if available:
                chosen = self.places[(available & -available).bit_length()-1]
                if not complete(text, chosen):
                    raise ValueError(("No completion", text, chosen))
        return self.code(bits), repeats(fiber(key, "E"))

    def populations(self):
        result = Counter()
        codes = cache(self.code)
        for parts in partitions(SIGNS, self.groups):
            order = earlier(parts)
            active = Counter({(0, self.universe, "-"): 1})
            for g in order:
                nxt = Counter()
                for (used, bits, signs), weight in active.items():
                    for j, c in enumerate(LABELS):
                        if used & (1 << j):
                            continue
                        key = used | (1 << j), bits & self.masks[g, c], repeats(g) if c == "E" else signs
                        nxt[key] += weight
                    nxt[used, bits & self.masks[g, "."], signs] += weight
                active = nxt
            for (used, bits, signs), weight in active.items():
                result[codes(bits), signs] += weight * perm(len(OTHER), len(order)-used.bit_count())
        return result


def distribution(rows, column):
    return Counter({(int(r["site"]), r["e_signs"]): int(r[column]) for r in rows if r["metric"] == "class"})


def measure(code, options):
    yield "all", "-", "base"
    for op, family in options.items():
        allowed = [v for j, v in family if code & (1 << j)]
        n = len(allowed)
        yield op, str(n), "sites"
        if not n:
            continue
        yield op, "-", "any"
        if not code & 1:
            yield op, "-", "new"
            yield op, str(n), "new_sites"
        for v in allowed:
            yield op, v.position, "any"
            if not code & 1:
                yield op, v.position, "new"
                if n == 1:
                    yield op, v.position, "only"


def index_rows(rows):
    return {(r["operation"], r["site"], r["metric"]): r for r in rows if r["metric"] != "class"}


def summary(index, sizes):
    options = {}
    for j, v in enumerate(index.options):
        options.setdefault(v.operation, []).append((j, v))
    groups = {}
    for code, _ in sizes:
        groups[code] = set(measure(code, options))
    return groups


def checked(rows, groups, column):
    data = distribution(rows, column)
    expected = Counter()
    for (code, _), weight in data.items():
        for k in groups[code]:
            expected[k] += weight
    actual = index_rows(rows)
    if actual.keys() != expected.keys() or any(int(actual[k][column]) != n for k, n in expected.items()):
        raise ValueError(("Different summary", column))
    return expected


def score(index, model, row, groups):
    text = row["reading"]
    if text == "-":
        if any(int(row[k]) for k in ("path", "chosen", "total")):
            raise ValueError("Missing nonzero path")
        return 0
    code, signs = index.profile(text)
    if row["metric"] == "class":
        fits = (code, signs) == (int(row["site"]), row["e_signs"])
    else:
        fits = (row["operation"], row["site"], row["metric"]) in groups[code]
    if not fits:
        raise ValueError(("Wrong membership", text, code, signs))
    clip = row["boundary"] == "clipped"
    noisy = row["model"] == "spelling"
    segments = row["segments"].split()
    distance = sum(a != b for a, b in zip(text, "".join(segments), strict=True))
    path = model.path(segments, clip)
    if distance > noisy or int(row["path"]) != path:
        raise ValueError(("Bad division", text, segments))
    exact, one = model.mass(text, clip)
    chosen = 325*exact+one if noisy else exact
    weighted = 325*path if noisy and not distance else path
    if int(row["chosen"]) != chosen or not weighted <= chosen <= int(row["total"]):
        raise ValueError(("Different score", text, chosen))
    return weighted


def select(rows, boundary, model):
    return [r for r in rows if r["boundary"] == boundary and r["model"] == model]


def verify(index, model, rows, groups, earlier_costs, name):
    weights = checked(rows, groups, "total")
    by_cost = {int(r["value"]): int(r["total"]) for r in earlier_costs if r["test"] == "changes"}
    if weights["all", "-", "base"] != sum(by_cost.values()) or weights["exact", "-", "any"] != by_cost[0]:
        raise ValueError("Base or exact population changed")
    if weights["replace", "-", "new"] != by_cost[1]:
        raise ValueError("Substitutions do not recover cost one")
    peaks = Counter()
    for r in rows:
        if r["metric"] == "class":
            value = score(index, model, r, groups)
            for k in groups[int(r["site"])]:
                peaks[k] = max(peaks[k], value)
    for k, r in index_rows(rows).items():
        if peaks[k] != score(index, model, r, groups):
            raise ValueError((name, "Different optimum path", k))


def main():
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--inputs", type=Path)
    parser.add_argument("--terms", type=Path)
    args = parser.parse_args()
    index = Positions()
    sizes = index.populations()
    raw = list(table(args.directory/"sites.tsv"))
    if sizes != distribution(raw, "readings"):
        raise ValueError("Different site distribution")
    groups = summary(index, sizes)
    checked(raw, groups, "readings")
    print(len(index.places), "viable placements,", len(sizes), "classes,", sum(sizes.values()), "readings", flush=True)
    if args.inputs is None and args.terms is None:
        return
    if not args.inputs or not args.terms:
        parser.error("Set both --inputs and --terms for language verification")
    for name, words in vocabularies(args.inputs, args.terms):
        model = Model(words)
        data = list(table(args.directory/(name+"-sites.tsv")))
        costs = list(table(args.directory/(name+"-profile.tsv")))
        for edge in ("whole", "clipped"):
            for channel in ("spelling", "literal"):
                rows = select(data, edge, channel)
                if [{k: r[k] for k in raw[0]} for r in rows] != raw:
                    raise ValueError("Site counts do not agree")
                verify(index, model, rows, groups, select(costs, edge, channel), name)
        print(name, len(data), "rows verified", flush=True)
        del model


if __name__ == "__main__":
    main()
