import csv
import sys
from collections import Counter
from functools import cache
from pathlib import Path

from breaks import complete
from wheels import injective, pack, partitions, readings, solution, strict


def variants(data):
    x, y = ("".join((data / f"z{n}.txt").read_text().split()) for n in (13, 32))
    if (len(x), len(y), len(set(x + y))) != (13, 32, 32):
        raise ValueError("Inconsistent source")
    yield "printed", x, y
    yield "short132", x[:9] + x[10] + x[9] + x[11:], y
    yield "short312", x[:8] + x[10] + x[8:10] + x[11:], y
    yield "adjacent", x, y[:6] + y[7] + y[6] + y[8:]


def windows(x, y):
    for n in range(2, min(len(x), len(y)) + 1):
        for i in range(len(x) - n + 1):
            for j in range(len(y) - n + 1):
                yield i, j, n


def catalog(x, y):
    for i, j, n in windows(x, y):
        classes = pack(x, y, partitions(x, y, [(i, j, n)]))
        common = solution(x, y, classes)
        first = solution(x, "", classes)
        second = solution("", y, classes)
        best = complete(x, y, classes)
        split = complete(x, y, classes, True)
        if best.cost > common.by_breaks.breaks or split.cost > best.cost:
            raise ArithmeticError("Inconsistent order costs")
        if strict(x, y, classes) != (common.by_breaks.breaks == 0):
            raise ArithmeticError("Strict feasibility disagrees with minimum costs")
        if strict("", y, classes) != (second.by_breaks.breaks == 0):
            raise ArithmeticError("Restricted feasibility disagrees with minimum costs")
        one = injective(x, classes)
        u, v = readings(x, y, classes)
        if u[i : i + n] != v[j : j + n]:
            raise ArithmeticError("Missing required equality")
        yield (
            i + 1,
            j + 1,
            n,
            best.cost,
            common.by_skips.skips,
            split.cost,
            first.by_skips.skips + second.by_skips.skips,
            second.by_breaks.breaks if one else "",
            second.by_skips.skips if one else "",
            u,
            v,
            ",".join(best.first),
            common.by_skips.order,
            ",".join(split.first),
            first.by_skips.order,
            ",".join(split.second),
            second.by_skips.order,
            second.by_breaks.order if one else "",
            common.by_breaks.breaks,
            first.by_breaks.breaks + second.by_breaks.breaks,
            *readings(x, y, best.classes),
            *readings(x, y, split.classes),
        )


def format_set(indices):
    return ",".join(str(i) for i in indices)


def classify(x, y):
    def allowed(required):
        classes = partitions(x, y, required)
        if not strict(x, y, classes):
            return None
        return readings(x, y, pack(x, y, classes))

    sites = tuple(r for r in windows(x, y) if r[2] == 2 and allowed([r]) is not None)
    if len(sites) > 18:
        raise ValueError("Too many masks for direct enumeration")

    @cache
    def witness(mask):
        return allowed([sites[j] for j in range(len(sites)) if mask & (1 << j)])

    def bits(mask):
        return tuple(i for i in range(len(sites)) if mask & (1 << i))

    def closure(a, b):
        return sum(1 << t for t, (i, j, n) in enumerate(sites) if a[i : i + n] == b[j : j + n])

    minimal = []
    realized = {}
    for mask in range(1 << len(sites)):
        pair = witness(mask)
        if pair is None:
            if all(witness(mask ^ (1 << t)) is not None for t in bits(mask)):
                minimal.append(bits(mask))
            continue
        full = closure(*pair)
        if full & mask != mask or closure(*witness(full)) != full:
            raise ArithmeticError("Nonidempotent closure")
        if full == mask:
            realized[mask] = pair
    families = []
    for mask, pair in sorted(realized.items(), key=lambda entry: (entry[0].bit_count(), bits(entry[0]))):
        maximum = not any(other != mask and other & mask == mask for other in realized)
        families.append((format_set(bits(mask)), mask.bit_count(), int(maximum), *pair))
    return sites, families, sorted(minimal)


def write(path, header, records):
    with path.open("w", newline="") as out:
        table = csv.writer(out, delimiter="\t", lineterminator="\n")
        table.writerow(header.split())
        table.writerows(records)


def analyze(data, out):
    out.mkdir(parents=True, exist_ok=True)
    cases = list(variants(data))
    _, x, y = cases[0]
    sites, families, bad = classify(x, y)
    write(
        out / "sites.tsv",
        "id x y left right",
        ((t, i + 1, j + 1, x[i : i + n], y[j : j + n]) for t, (i, j, n) in enumerate(sites)),
    )
    write(out / "families.tsv", "sites count maximal short long", families)
    write(out / "incompatible.tsv", "sites", ((format_set(g),) for g in bad))
    print(len(sites), len(families), sum(r[2] for r in families), Counter(map(len, bad)))
    rows = []
    detail = []
    for name, x, y in cases:
        outcomes = list(catalog(x, y))
        detail.extend((name, *row) for row in outcomes)
        for index, model in ((3, "common"), (5, "independent"), (7, "restricted")):
            for n in range(2, 14):
                active = [r for r in outcomes if r[2] == n and r[index] != ""]
                if not active:
                    continue
                low = [min(r[j] for r in active) for j in (index, index + 1)]
                rows.append(
                    (
                        name,
                        model,
                        n,
                        len(active),
                        *[sum(r[index] <= k for r in active) for k in (0, 1, 2, 3)],
                        low[0],
                        sum(r[index] == low[0] for r in active),
                        low[1],
                        sum(r[index + 1] == low[1] for r in active),
                    )
                )
    write(
        out / "costs.tsv",
        "variant model length possible strict one two three breaks at_breaks skips at_skips",
        rows,
    )
    write(
        out / "windows.tsv",
        "variant x y length breaks skips separate_breaks separate_skips short_breaks short_skips "
        "left right joint_b joint_s first_b first_s second_b second_s restricted_b "
        "unmerged_b unmerged_separate_b joint_left joint_right separate_left separate_right",
        detail,
    )


if __name__ == "__main__":
    analyze(*map(Path, sys.argv[1:]))
