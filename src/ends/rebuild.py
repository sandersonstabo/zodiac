import sys
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial, perm
from pathlib import Path

from alignment import comparison
from census import first, keep, save, sources
from chain import inversions, predict
from hidden import order_flags
from inverse import aligned, completions, mark_rotations, mask, turned


def subsets(s):
    return ["".join(t) for n in range(len(s) + 1) for t in combinations(s, n)]


def complete(known, loc, cols):
    fillings = {}
    aim = "".join(sorted(loc, key=loc.get))
    orders = {}
    for assigned in aligned(loc, cols, len(known)):
        for x in completions(known, assigned, fillings):
            order = first(x)
            if order not in orders:
                orders[order] = turned(keep(order, loc)) == aim and keep(turned(order), loc) == aim
            if orders[order]:
                yield x


def circled(x):
    return [i for i, c in enumerate(x) if c == "0"]


def measures(x, ref, prev, marks, cols):
    order = first(x)
    sites = circled(x)
    distance = inversions(keep(order, prev), predict(prev, order, True))
    return (
        "".join(c for i, c in enumerate(x) if i % 2 == 1 and x.count(c) == 1),
        sites == circled(ref),
        sites[1] - sites[0] == sites[2] - sites[1] == 2,
        len(mark_rotations(x, marks, cols)) == 1,
        distance,
        all(x.count(a) == ref.count(b) for a, b in zip(x, ref, strict=True)),
    )


def population(k, rule):
    placements = {
        "fixed": perm(6, k),
        "step": 5 * perm(6, k) + 4 * perm(3, k),
        "free": perm(6, k) * comb(13 - k, 3),
    }
    return placements[rule] * factorial(10 - k) // 8


def summary(ref, prev, marks, cols, accepted):
    singles = "".join(c for c in ref if ref.count(c) == 1)
    groups = {}
    for x in sorted(accepted):
        even, fixed, step, same, dist, like = measures(x, ref, prev, marks, cols)
        for rule in ["free"] + ["step"] * step + ["fixed"] * fixed + ["shape"] * like:
            for labels in subsets(keep(singles, even)) if rule != "shape" else [singles]:
                groups.setdefault((rule, labels), []).append((x, same, dist))
    yield (
        "circle",
        "even",
        "population",
        "both",
        "coincident",
        "perfect",
        "near",
        "coincident_near",
        "first",
        "other",
        "near_other",
    )
    for rule in ("free", "step", "fixed", "shape"):
        for labels in subsets(singles) if rule != "shape" else [singles]:
            rows = groups[rule, labels]
            n = 2160 if rule == "shape" else population(len(labels), rule)
            if not any(x == ref and d <= 1 for x, _, d in rows):
                raise ValueError("Missing observed order")
            yield (
                rule,
                labels or "-",
                n,
                len(rows),
                sum(s for _, s, _ in rows),
                sum(d == 0 for _, _, d in rows),
                sum(d <= 1 for _, _, d in rows),
                sum(s and d <= 1 for _, s, d in rows),
                min(rows)[0],
                next((x for x, _, _ in rows if x != ref), "-"),
                next((x for x, _, d in rows if x != ref and d <= 1), "-"),
            )


def check(known, loc, cols, prior, accepted):
    variants = [("light", "z[K"), ("single", "Ez[K"), ("shape", "Ez[K"), ("marks", "z[")]
    tally = Counter()
    overlap = set()
    permuted = tuple(set(permutations(keep(known, set("AKEMN")))))
    for seats in permutations(range(1, len(known), 2), 2):
        template = [""] * len(known)
        for i, c in zip(seats, "z[", strict=True):
            template[i] = c
        for i in circled(known):
            template[i] = "0"
        free = [i for i, c in enumerate(template) if not c]
        for rest in permuted:
            for j, c in zip(free, rest, strict=True):
                template[j] = c
            x = "".join(template)
            k = x.index("K") % 2
            e = x.index("E") % 2
            same = k and e and all(x.count(c) == known.count(d) for c, d in zip(x, known, strict=True))
            top = comparison(x, loc, cols)[0] >= 4
            full, reduced = order_flags(x, loc, prior)[2:4]
            if full and reduced and top:
                overlap.add(x)
            for flag, (group, _) in zip([k, k and e, same, True], variants, strict=True):
                if flag:
                    tally[group, full, reduced, top] += 1
    given = {x for x in accepted if circled(x) == circled(known) and x.index("[") % 2 and x.index("z") % 2}
    if overlap != given:
        raise ValueError("Independent enumeration disagrees")
    yield "group", "full", "reduced", "columns", "total"
    for name, labels in variants:
        for needed in product([False, True], repeat=3):
            count = sum(
                n
                for (key, *flags), n in tally.items()
                if key == name and all(a or not b for a, b in zip(flags, needed, strict=True))
            )
            if not any(needed) and count != (population(len(labels), "fixed") if name != "shape" else 2160):
                raise ValueError("Wrong population")
            yield name, *map(int, needed), count


def analyze(base, folder):
    raw, _, _ = sources(base)
    ref = raw["z13"]
    loc, marks, cols, _ = mask(ref, raw["z32"])
    prev = first(raw["z340"])
    accepted = set(complete(ref, loc, cols))
    save(folder / "rebuild.tsv", summary(ref, prev, marks, cols, accepted))
    save(folder / "recheck.tsv", check(ref, loc, cols, set(prev) & set(raw["z408"]), accepted))


if __name__ == "__main__":
    analyze(Path(sys.argv[1]), Path(sys.argv[2]))
