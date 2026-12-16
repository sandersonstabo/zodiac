import sys
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

from census import codes, ends, first, keep, save, sources


def inversions(a, b):
    place = {c: i for i, c in enumerate(b)}
    if len(set(a)) != len(a) or set(a) != place.keys() or len(a) != len(b):
        raise ValueError("Orders must contain the same distinct labels")
    return sum(place[x] > place[y] for i, y in enumerate(a) for x in a[:i])


def predict(a, b, full):
    return keep(ends(a), set(b)) if full else ends(keep(a, set(b)))


def relative(a, b, full):
    p = predict(a, b, full)
    y = keep(b, set(a))
    return len(y), inversions(p, y)


def triplets(raw):
    yield ("x", "y", "z", "unfiltered", "length1", "distance1", "length2", "distance2", "total")
    for keys in combinations(codes, 3):
        x, y, z = (first(raw[k]) for k in keys)
        for full in (True, False):
            n, d = relative(x, y, full)
            m, e = relative(y, z, full)
            yield (*keys, int(full), n, d, m, e, d + e)


def intersection(raw):
    shared = set.intersection(*(set(raw[k]) for k in codes))
    yield ("x", "y", "earlier", "later", "positions", "full", "shared", "full_distance", "shared_distance")
    for k, n in combinations(codes, 2):
        a, b = raw[k], raw[n]
        x = keep(first(a), shared)
        y = keep(first(b), shared)
        p, q = predict(first(a), y, True), predict(first(a), y, False)
        yield (k, n, x, y, ",".join(str(b.index(c) + 1) for c in y), p, q, inversions(p, y), inversions(q, y))


def relabel(raw):
    a = first(raw["z340"])
    x = raw["z13"]
    signs = first(x)
    b = first(raw["z32"])
    left = set(a) & set(signs)
    right = set(b) & set(signs)
    y = keep(b, right)
    pred = [predict(a, signs, full) for full in (False, True)]
    distance = [inversions(guess, keep(signs, left)) for guess in pred]
    old = Counter(x)
    specials = {c for c in signs if not c.isupper()}
    totals = Counter()
    good = []
    for permutation in permutations(signs):
        t = "".join(permutation)
        keep_special = all(c == d for c, d in zip(signs, t, strict=True) if c in specials)
        preserve = all(old[c] == old[d] for c, d in zip(signs, t, strict=True))
        prev = keep(t, left)
        gaps = []
        for full in (False, True):
            u = inversions(pred[int(full)], prev)
            v = inversions(predict(t, b, full), y)
            gaps.append((u, v))
        groups = ["all"]
        if keep_special:
            groups.append("special")
        if preserve:
            groups.append("counts")
        if preserve and keep_special:
            groups.append("both")
        for group in groups:
            for name, (d, e) in zip(("shared", "full"), gaps, strict=True):
                totals[group, name, d, e] += 1
            for k in (1, 2):
                anchored = any(e == 0 and d <= k for d, e in gaps)
                together = any(e + d <= k for d, e in gaps)
                totals[group, f"either{k}", int(anchored), int(together)] += 1
        if any(d + e <= 1 for d, e in gaps):
            good.append((t, int(t == signs), int(keep_special), int(preserve), *gaps[0], *gaps[1]))
    summary = [
        (
            "set",
            "rule",
            "distance",
            "assignments",
            "first_near",
            "second_exact",
            "both_exact",
            "as_close",
            "sum_at_most",
        )
    ]
    for group in groups_all:
        for j, name in enumerate(["shared", "full", "either1", "either2"]):
            table = [(d, e, q) for (g, m, d, e), q in totals.items() if g == group and m == name]
            n = sum(q for _, _, q in table)
            if j < 2:
                dmax = distance[j]
                summary.append(
                    (
                        group,
                        name,
                        dmax,
                        n,
                        sum(q for d, e, q in table if d <= dmax),
                        sum(q for d, e, q in table if e == 0),
                        sum(q for d, e, q in table if d + e == 0),
                        sum(q for d, e, q in table if e == 0 and d <= dmax),
                        sum(q for d, e, q in table if d + e <= dmax),
                    )
                )
            else:
                summary.append(
                    (
                        group,
                        "either",
                        j - 1,
                        n,
                        "",
                        "",
                        "",
                        sum(q for d, e, q in table if d),
                        sum(q for d, e, q in table if e),
                    )
                )
    return summary, [
        ("first", "actual", "special", "counts", "shared_left", "shared_right", "full_left", "full_right"),
        *good,
    ]


groups_all = ("all", "special", "counts", "both")


def analyze(base, d):
    raw, _, _ = sources(base)
    d.mkdir(parents=True, exist_ok=True)
    save(d / "triples.tsv", triplets(raw))
    save(d / "intersection.tsv", intersection(raw))
    counts, orders = relabel(raw)
    save(d / "relabel.tsv", counts)
    save(d / "nearest.tsv", orders)


if __name__ == "__main__":
    analyze(Path(sys.argv[1]), Path(sys.argv[2]))
