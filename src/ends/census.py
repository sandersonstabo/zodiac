import csv
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
from pathlib import Path
from statistics import fmean

codes = ("z408", "z340", "z13", "z32")
layers = ("right", "first", "last", "whole", "cyclic")


def first(s):
    return "".join(dict.fromkeys(s))


def keep(s, letters):
    return "".join(x for x in s if x in letters)


def ends(s):
    return "".join(s[-1 - i // 2] if i % 2 == 0 else s[i // 2] for i in range(len(s)))


def restore(s):
    return s[1::2] + s[::2][::-1]


def variants(s):
    for x in (s, s[::-1]):
        for value in (x, ends(x), restore(x)):
            yield value
            yield value[::-1]


def family(x, links):
    a = first(x)
    b = first(x[::-1])[::-1]
    primary = {ends(keep(a, links))}
    early = set(variants(keep(a, links)))
    either = early.union(variants(keep(b, links)))
    all_orders = either.union(keep(p, links) for source in (a, b) for p in variants(source))
    cyclic = {p[k:] + p[:k] for p in all_orders for k in range(len(p))}
    return primary, early, either, all_orders, cyclic


def check_pair(x, y):
    links = set(x) & set(y)
    expected = ends(keep(first(x), links))
    actual = keep(first(y), links)
    also = keep(ends(first(x)), links)
    fixed = sum(a == b for a, b in zip(expected, actual, strict=True))
    common = sum(actual.index(a) < actual.index(b) for a, b in combinations(expected, 2))
    return (len(links), expected, actual, also, int(expected == actual), fixed, common, comb(len(links), 2))


def abbreviate(raw, key):
    first_sign = {}
    return "".join(first_sign.setdefault(key[c], c) for c in raw)


def order(text, sequence):
    if sorted(sequence) != list(range(1, len(text) + 1)):
        raise ValueError("Incomplete reading path")
    return "".join(text[i - 1] for i in sequence)


def sources(base):
    raw = {code: "".join((base / "raw" / f"{code}.txt").read_text().split()) for code in codes}
    if tuple(map(len, raw.values())) != (408, 340, 13, 32):
        raise ValueError("Unexpected message lengths")
    root = base / "solutions"
    route = list(map(int, (root / "z340-route.tsv").read_text().split()))
    recovered = dict(raw, z340=order(raw["z340"], route))
    keys = {}
    for code in codes[:2]:
        pairs = [line.split("\t") for line in (root / f"{code}-key.tsv").read_text().splitlines()]
        keys[code] = dict(pairs)
        if len(keys[code]) != len(pairs) or set(keys[code]) != set(raw[code]):
            raise ValueError("Inconsistent key")
    return raw, recovered, keys


def whole_pairs(raw, reading):
    yield ("order", "x", "y", "size", "predicted", "actual", "unfiltered", "exact", "fixed", "pairs", "possible")
    for label, table in (("printed", raw), ("reading", reading)):
        for x, y in combinations(codes, 2):
            if label == "reading" and "z340" not in (x, y):
                continue
            yield (label, x, y, *check_pair(table[x], table[y]))


def masks(x, y):
    yield (
        "shared",
        "single",
        "double",
        "triple",
        "profile",
        "actual",
        "same",
        "front",
        "powers",
        "start_powers",
        "predicted",
        "unfiltered",
    )
    initial = first(x)
    actual = keep(initial, set(y))
    four = "".join(x[i - 1] for i in (1, 2, 4, 8))
    for choice in combinations(initial, 5):
        links = "".join(choice)
        a = ends(links)
        b = keep(ends(initial), links)
        counts = Counter(x.count(c) for c in links)
        yield (
            links,
            *[counts[n] for n in (1, 2, 3)],
            int(counts[1] == 3 and counts[2] == 2),
            int(links == actual),
            int(a == b),
            int(b.startswith(ends(initial)[:4])),
            int(set(four) <= set(links)),
            int(links.startswith(four)),
            a,
            b,
        )


def spacings(x, locations):
    return all(
        any(
            x[i] in locations and x[i + d] in locations and locations[x[i + d]] - locations[x[i]] == d
            for i in range(len(x) - d)
        )
        for d in (1, 2)
    )


def arrangements(x, y):
    links = keep(first(y), set(x))
    groups = family(x, set(links))
    slots = [y.index(c) for c in links]
    yield ("order", "spacing", *layers)
    for p in permutations(links):
        name = "".join(p)
        yield (name, int(spacings(x, dict(zip(name, slots, strict=True)))), *(int(name in g) for g in groups))


def masked(x, y):
    labels = keep(first(y), set(x))
    targets = [i for i, c in enumerate(y) if "A" <= c <= "Z" and y.count(c) == 1]
    fixed = {c: y.index(c) for c in labels if not c.isupper()}
    if set(keep(labels, {y[i] for i in targets})) != set("AEM") or len(targets) != 15:
        raise ValueError("Unexpected capital pool")
    yield ("A", "E", "M", "order", "ends", "width", "gaps", "actual")
    for p in permutations(targets, 3):
        assign = {**fixed, **dict(zip("AEM", p, strict=True))}
        name = "".join(sorted(assign, key=assign.get))
        cols = [i % 17 for i in assign.values()]
        yield (
            *(i + 1 for i in p),
            name,
            int(name == ends(keep(first(x), set(labels)))),
            int(max(cols) - min(cols) < 5),
            int(spacings(x, assign)),
            int(all(y[i] == c for c, i in assign.items())),
        )


@lru_cache(maxsize=8192)
def numbered(pattern, links):
    base = keep(first(pattern), set(links))
    letters = {a: str(i + 1) for i, a in enumerate(base)}
    signature = {
        "".join(letters[x] for x in t): i for i, g in reversed(list(enumerate(family(pattern, links)))) for t in g
    }
    return signature


def windows(text, key, short):
    ys = []
    for i in range(len(text) - 31):
        raw = text[i : i + 32]
        hist = Counter(raw)
        ys.append((i, first(raw), set(hist), {c for c, n in hist.items() if n > 1}))
    for i in range(len(text) - 12):
        x = text[i : i + 13]
        if short:
            x = abbreviate(x, key)
            if sorted(Counter(x).values()) != [1, 1, 1, 1, 2, 2, 2, 3]:
                continue
        labels = first(x)
        signs = set(labels)
        translation = {c: chr(65 + j) for j, c in enumerate(labels)}
        pattern = "".join(translation[c] for c in x)
        for j, y, ysign, repeats in ys:
            if i < j + 32 and j < i + 13:
                continue
            shared = signs & ysign
            if len(shared) != 5 or shared & repeats:
                continue
            links = keep(labels, shared)
            sig = "".join(translation[c] for c in links)
            label = "".join(str(links.index(c) + 1) for c in y if c in shared)
            rules = numbered(pattern, sig)
            ranked = rules.get(label, len(layers))
            yield (
                i,
                j,
                len(signs),
                links,
                label,
                ranked,
                tuple(sum(v <= k for v in rules.values()) for k in range(len(layers))),
            )


def grouped(raw, reading, keys):
    records = [
        (
            "source",
            "order",
            "sample",
            "direction",
            "signs",
            "rule",
            "starts",
            "pairs",
            "hits",
            "hit_starts",
            "fraction",
            "mean",
            "null",
            "null_mean",
        )
    ]
    hits = [("source", "order", "sample", "x", "y", "signs", "shared", "order_predicted")]
    for code, text, layout in (
        ("z408", raw["z408"][:390], "printed"),
        ("z340", raw["z340"], "printed"),
        ("z340", reading["z340"], "reading"),
    ):
        for simplified in (False, True):
            if simplified and code == "z340" and layout == "printed":
                continue
            tag = code, layout, "short" if simplified else "original"
            groups = defaultdict(lambda: defaultdict(list))
            for i, j, n, links, label, k, sizes in windows(text, keys[code], simplified):
                if k == 0:
                    hits.append((*tag, i + 1, j + 1, n, links, label))
                for direction in ("all", "xy" if i < j else "yx"):
                    for count in (0, n):
                        groups[direction, count][i].append((k, sizes))
            for (direction, count), starts in sorted(groups.items()):
                pairs = sum(len(v) for v in starts.values())
                for j, name in enumerate(layers):
                    numbers = [sum(k <= j for k, _ in v) for v in starts.values()]
                    expected = [sum(r[j] for _, r in v) / 120 for v in starts.values()]

                    def avg(values, starts=starts):
                        return fmean(c / len(v) for c, v in zip(values, starts.values(), strict=True))

                    records.append(
                        (
                            *tag,
                            direction,
                            count or "all",
                            name,
                            len(starts),
                            pairs,
                            sum(numbers),
                            sum(x > 0 for x in numbers),
                            sum(numbers) / pairs,
                            avg(numbers),
                            sum(expected) / pairs,
                            avg(expected),
                        )
                    )
    return records, hits


def save(path, rows):
    with path.open("w") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n", quoting=csv.QUOTE_NONE, quotechar=None)
        for row in rows:
            writer.writerow(format(x, ".10g") if isinstance(x, float) else x for x in row)


def analyze(base, d):
    raw, reading, keys = sources(base)
    x, y = raw["z13"], raw["z32"]
    d.mkdir(exist_ok=True, parents=True)
    save(d / "pairs.tsv", whole_pairs(raw, reading))
    save(d / "subsets.tsv", masks(x, y))
    save(d / "arrangements.tsv", arrangements(x, y))
    save(d / "locations.tsv", masked(x, y))
    result, hits = grouped(raw, reading, keys)
    save(d / "windows.tsv", result)
    save(d / "matches.tsv", hits)


if __name__ == "__main__":
    analyze(Path(sys.argv[1]), Path(sys.argv[2]))
