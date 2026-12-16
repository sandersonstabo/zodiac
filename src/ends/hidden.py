import sys
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path

from census import ends, first, keep, save, sources, spacings
from chain import inversions, predict

checks = ("width", "spacings", "full", "restricted", "powers")


def order_flags(x, locations, older):
    seen = set(locations)
    y = "".join(sorted(locations, key=locations.get))
    columns = [i % 17 for i in locations.values()]
    all_four = seen & older
    return (
        max(columns) - min(columns) < 5,
        spacings(x, locations),
        predict(first(x), y, True) == y,
        predict(first(x), y, False) == y,
        {x[i - 1] for i in (1, 2, 4, 8)} == all_four and len(all_four) == 4,
    )


def aggregate(histogram):
    for mask in product([False, True], repeat=len(checks)):
        keepers = [
            quantity
            for flags, quantity in histogram.items()
            if all(not m or f for m, f in zip(mask, flags, strict=True))
        ]
        yield mask, sum(keepers)


def compact(mask):
    return "+".join(k for k, m in zip(checks, mask, strict=True) if m) or "none"


def examine(raw):
    x, y = raw["z13"], raw["z32"]
    pool = [i for i, c in enumerate(y) if c.isupper() and y.count(c) == 1]
    fixed = {c: y.index(c) for c in set(x) & set(y) if not c.isupper()}
    older = set(raw["z408"]) & set(raw["z340"])
    alphabet = "".join(c for c in first(x) if c.isupper())
    if len(pool) != 15 or fixed.keys() != set("z[") or set(alphabet) - older:
        raise ValueError("Mask is not invariant under swapping the five capital letters")
    target = {c: y.index(c) for c in alphabet if c in y}
    hidden = {}
    details = [("letters", "positions", "order", "power", "full", "restricted", "true")]
    for letters in combinations(alphabet, 3):
        hist = Counter()
        for slots in permutations(pool, 3):
            assigned = dict(zip(letters, slots, strict=True))
            loc = fixed | assigned
            flags = order_flags(x, loc, older)
            hist[flags] += 1
            if flags[0] and flags[1]:
                order = "".join(sorted(loc, key=loc.get))
                details.append(
                    (
                        "".join(letters),
                        ",".join(str(i + 1) for i in slots),
                        order,
                        int(flags[4]),
                        int(flags[2]),
                        int(flags[3]),
                        int(assigned == target),
                    )
                )
        hidden["".join(letters)] = dict(aggregate(hist))
    masks = list(next(iter(hidden.values())))
    counts = [("checks", *hidden, "sets", "total")]
    for mask in masks:
        line = [v[mask] for v in hidden.values()]
        counts.append((compact(mask), *line, sum(n > 0 for n in line), sum(line)))
    anchors = first(raw["z340"])
    pred = predict(anchors, first(x), True)
    aliases = [
        (
            "x",
            "distance",
            "actual",
            "same_counts",
            "checks",
            "sets",
            "total",
            "target_set",
            "target_position",
            "letters",
        )
    ]
    for perm in permutations(alphabet):
        table = str.maketrans(alphabet, "".join(perm))
        label = x.translate(table)
        delta = inversions(pred, keep(first(label), set(anchors)))
        same = all(x.count(a) == label.count(a) for a in alphabet)
        flags = order_flags(label, fixed | target, older)
        for mask in masks:
            passing = {"".join(sorted(k.translate(table))): v[mask] for k, v in hidden.items() if v[mask]}
            targets = passing.get("".join(sorted(target)), 0)
            ok = all(not m or f for m, f in zip(mask, flags, strict=True))
            if ok and not targets:
                raise ValueError("Relabeling lost a valid placement")
            aliases.append(
                (
                    first(label),
                    delta,
                    int(x == label),
                    int(same),
                    compact(mask),
                    len(passing),
                    sum(passing.values()),
                    targets,
                    int(ok),
                    ",".join(sorted(passing)) or "-",
                )
            )
    return counts, details, aliases


def patterns(n, k):
    if not 0 <= k <= n:
        raise ValueError("Impossible subset")
    states = Counter({(0, ()): 1})
    for t in range(n):
        new = Counter()
        for (left, p), q in states.items():
            if k - len(p) < n - t:
                new[left, p] += q
            if len(p) < k:
                if t % 2:
                    new[left + 1, (*p, left)] += q
                else:
                    new[left, (*p, k - 1 - len(p) + left)] += q
        states = new
    result = Counter()
    for (_, p), q in states.items():
        result[p] += q
    if sum(result.values()) != comb(n, k):
        raise ValueError("Lost a rank sequence")
    return result


def frequencies(p):
    k = len(p)
    restricted = tuple(k - 1 - i // 2 if i % 2 == 0 else i // 2 for i in range(k))
    total = Counter()
    for s in permutations(range(k)):

        def distance(order, s=s):
            return inversions(tuple(s[i] for i in order), range(k))

        a, b = distance(p), distance(restricted)
        total["full", a] += 1
        total["restricted", b] += 1
        total["either", min(a, b)] += 1
        total["both", max(a, b)] += 1
    return total


def independent(raw):
    older = first(raw["z340"])
    x = first(raw["z13"])
    y = first(raw["z32"])
    given = keep(older, set(x))
    known = keep(ends(older), set(x))
    current = tuple(given.index(c) for c in known)
    n = len(older)
    k = len(given)
    f = predict(x, y, True)
    if f != predict(x, y, False):
        raise ValueError("Outer predictions disagree on the second event")
    digits = Counter(inversions(p, f) for p in permutations(f))
    histogram = patterns(n, k)
    if current not in histogram:
        raise ValueError("Missing observed order")
    split = [("pattern", "number", "actual", "same", "either0", "either1", "either2", "both0", "both1", "both2")]
    all_counts = Counter()
    for pattern, q in sorted(histogram.items()):
        left = frequencies(pattern)
        for i, v in left.items():
            all_counts[i] += v * q
        split.append(
            (
                "".join(str(c + 1) for c in pattern),
                q,
                int(pattern == current),
                int(ends(given) == "".join(given[i] for i in pattern)),
                *(
                    sum(left[name, d] for d in range(limit + 1))
                    for name in ["either", "both"]
                    for limit in range(3)
                ),
            )
        )
    results = [
        ("positions", "rule", "distance", "second_exact", "total_distance", "total", "rate_second", "rate_sum")
    ]
    for kind, masses, size in [("fixed", frequencies(current), 1), ("random", all_counts, comb(n, k))]:
        denominator = factorial(k) * factorial(len(f)) * size
        for name in ["full", "restricted", "either", "both"]:
            for limit in range(3):
                exact = sum(masses[name, d] for d in range(limit + 1))
                near = sum(masses[name, d] * digits[t] for d in range(limit + 1) for t in range(limit - d + 1))
                results.append(
                    (kind, name, limit, exact, near, denominator, exact / denominator, near / denominator)
                )
    return results, split


def final_slots(raw):
    x, y = raw["z13"], raw["z32"]
    original = keep(first(y), set(x))
    slots = [y.index(c) for c in original]
    older = set(raw["z408"]) & set(raw["z340"])
    yield ("order", "fixed", "spacing", "full", "restricted", "true")
    for p in permutations(original):
        positions = dict(zip(p, slots, strict=True))
        fixed = all(positions[c] == y.index(c) for c in original if not c.isupper())
        flags = order_flags(x, positions, older)
        yield ("".join(p), int(fixed), int(flags[1]), int(flags[2]), int(flags[3]), int("".join(p) == original))


def analyze(base, folder):
    raw, _, _ = sources(base)
    folder.mkdir(parents=True, exist_ok=True)
    for table, rows in zip(
        ["masked", "narrow", "controls", "independent", "patterns", "last"],
        (*examine(raw), *independent(raw), final_slots(raw)),
        strict=True,
    ):
        save(folder / f"{table}.tsv", rows)


if __name__ == "__main__":
    analyze(Path(sys.argv[1]), Path(sys.argv[2]))
