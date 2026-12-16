import csv
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from alignment import comparison
from census import first, keep, save, sources
from chain import inversions, predict
from inverse import completions, mask

groups = ("free", "fixed", "hook", "marks", "light", "single", "shape")
requirements = ("-", "-", "[", "z[", "zK[", "EzK[", "EzK[")


def read(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def score(x, y, before):
    loc, _, cols, _ = mask(x, y)
    order = first(x)
    actual = keep(first(y), loc)
    maximum, _, shifts = comparison(x, loc, cols)
    incoming = inversions(keep(order, before), predict(before, order, True))
    return (
        maximum,
        int(predict(order, actual, True) == actual),
        int(predict(order, actual, False) == actual),
        incoming,
        ",".join(map(str, shifts)),
    )


def exchange(s, i, j):
    if not 0 <= i < j < len(s):
        raise ValueError("Expect distinct increasing indices")
    return s[:i] + s[j] + s[i + 1 : j] + s[i] + s[j + 1 :]


def exchanges(x, y, before):
    yield (
        "message",
        "left",
        "right",
        "distance",
        "same_row",
        "units",
        "maximum",
        "full",
        "reduced",
        "incoming",
        "shifts",
        "text",
    )
    for name, source in [("z13", x), ("z32", y)]:
        for i, j in combinations(range(len(source)), 2):
            if source[i] == source[j]:
                continue
            variant = exchange(source, i, j)
            a, b = (variant, y) if name == "z13" else (x, variant)
            units = int(source.count(source[i]) == 1) + int(source.count(source[j]) == 1)
            yield (name, i + 1, j + 1, j - i, int(i // 17 == j // 17), units, *score(a, b, before), variant)


def exact(x, y, before):
    loc, _, cols, _ = mask(x, y)
    fillings = {}
    seen = set()
    for shift in range(len(x)):
        assignment = {(cols[i] + shift) % len(x): c for c, i in loc.items()}
        if len(assignment) != len(loc):
            continue
        for variant in completions(x, assignment, fillings):
            if variant not in seen:
                seen.add(variant)
                yield variant, score(variant, y, before)


def totals(folder):
    rows = read(folder / "column-scores.tsv")
    recheck = read(folder / "recheck.tsv")
    reverse = read(folder / "rebuild.tsv")
    yield "group", "full", "reduced", "prior", "minimum", "count"
    for i, name in enumerate(groups):
        values = [
            tuple(int(row[k]) for k in ("full", "reduced", "distance", "maximum", "count"))
            for row in rows
            if groups.index(row["group"]) >= i
        ]
        tally = {}
        for a, b in product(range(2), repeat=2):
            for d in [15, 1, 0]:
                counts = Counter()
                for left, right, changes, maximum, n in values:
                    if left >= a and right >= b and changes <= d:
                        counts[maximum] += n
                for m in range(6):
                    n = sum(v for k, v in counts.items() if k >= m)
                    yield name, a, b, d, m, n
                    tally[a, b, d, m] = n
        rule = "free" if i == 0 else "shape" if i == 6 else "fixed"
        (ref,) = [r for r in reverse if r["circle"] == rule and r["even"] == requirements[i]]
        for field, key in zip(
            ["population", "both", "perfect", "near"],
            [(0, 0, 15, 0), (1, 1, 15, 4), (1, 1, 0, 4), (1, 1, 1, 4)],
            strict=True,
        ):
            if tally[key] != int(ref[field]):
                raise ValueError((name, key, tally[key], ref[field]))
        for r in recheck:
            if r["group"] != name:
                continue
            key = (int(r["full"]), int(r["reduced"]), 15, int(r["columns"]) * 4)
            if tally[key] != int(r["total"]):
                raise ValueError((name, key, tally[key], r))


def analyze(base, folder):
    raw, _, _ = sources(base)
    x, y, before = raw["z13"], raw["z32"], first(raw["z340"])
    save(folder / "column-totals.tsv", totals(folder))
    save(folder / "swaps.tsv", exchanges(x, y, before))
    results = sorted(exact(x, y, before))
    tab = Counter((a, b, d) for _, (m, a, b, d, _) in results if m == 5)
    expected = Counter()
    for r in read(folder / "column-scores.tsv"):
        if r["maximum"] == "5":
            expected[int(r["full"]), int(r["reduced"]), int(r["distance"])] += int(r["count"])
    if tab != expected or len(results) != sum(expected.values()):
        raise ValueError("Forcing all five gives different results")
    rows = [("x", "fixed", "positions", "full", "reduced", "prior", "shifts")]
    for s, (_, a, b, d, shifts) in results:
        if a and b or d == 0:
            rows.append(
                (
                    s,
                    int(all(s[j] == "0" for j in (4, 6, 8))),
                    sum(c != e for c, e in zip(s, x, strict=True)),
                    a,
                    b,
                    d,
                    shifts,
                )
            )
    save(folder / "perfect.tsv", rows)


if __name__ == "__main__":
    analyze(Path(sys.argv[1]), Path(sys.argv[2]))
