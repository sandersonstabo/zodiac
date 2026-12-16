import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import prod
from pathlib import Path

from catalog import variants, write
from wheels import pack, partitions, restrict, strict


def allocations(groups):
    if not groups:
        yield ()
        return
    head, *tail = groups
    for rest in allocations(tail):
        yield (head, *rest)
        for i, g in enumerate(rest):
            yield (*rest[:i], head + g, *rest[i + 1 :])


def key_counts(path):
    rows = [row.split("\t") for row in path.read_text().splitlines()]
    table = dict(rows)
    if len(table) != len(rows) or any(len(a) != 1 or len(b) != 1 or not "A" <= b <= "Z" for a, b in rows):
        raise ValueError("Invalid key")
    return Counter(table.values())


def allowance(x, y, groups):
    rest = set(y) - set("".join(groups))
    for g in groups:
        if strict(x, y, [g + "!"]):
            yield len(g), "!"
        else:
            yield len(g), "".join(c for c in y if c in rest and strict(x, y, [g + c]))


def aligned(x, y, site, patch):
    short = x[:5] + "M" + x[5:] if patch else x
    if patch and x[4:7] != "0K0":
        raise ValueError("Unsupported correction")
    roots = tuple(g for g in partitions(x, y, [site]) if set(g) & set(x))
    for classes in allocations(roots):
        if not strict(short, y, classes):
            continue
        groups = tuple(sorted(classes, key=lambda g: min(x.index(c) for c in g if c in x)))
        names = {s: chr(65 + i) for i, g in enumerate(groups) for s in g}
        shape = "".join(names[c] for c in x)
        requirements = tuple(allowance(short, y, groups))
        yield shape, groups, requirements


def vectors(required, counts):
    if not required:
        yield (), 1
        return
    (n, free), *rest = required
    for size, copies in counts.items():
        if copies and size >= n and (free or size == n):
            for other, ways in vectors(rest, counts - Counter({size: 1})):
                yield (size, *other), ways * copies


def complete(x, y, groups, sizes, available, required):
    pool = available - Counter(sizes)
    groups = tuple(
        g if extra == "!" else g + extra[: s - n] for g, s, (n, extra) in zip(groups, sizes, required, strict=True)
    )
    assigned = set("".join(groups))
    spare = "".join(c for c in y if c not in assigned)
    repeats = tuple(c for c, q in Counter(spare).items() if q > 1)
    once = "".join(c for c in spare if c not in repeats)
    if (
        not set(x) <= assigned
        or len(assigned) != sum(map(len, groups))
        or pool.total() < len(repeats)
        or sum(pool.elements()) < len(repeats) + len(once)
    ):
        raise ArithmeticError((x, y, groups, sizes, pool, spare))
    slots = sorted(pool.elements())
    fill = []
    for c, size in zip(
        sorted(repeats, key=lambda q: spare.rindex(q) - spare.index(q)), slots[: len(repeats)], strict=True
    ):
        middle = "".join(a for a in spare[spare.index(c) + 1 : spare.rindex(c)] if a in once)[: size - 1]
        if len(middle) + 1 != size:
            raise ArithmeticError("Unfilled repeated cycle")
        fill.append(c + middle)
        once = "".join(a for a in once if a not in middle)
    for size in slots[len(repeats) :]:
        if not once:
            break
        fill.append(once[:size])
        once = once[size:]
    if once or set("".join(fill)) != set(spare):
        raise ArithmeticError("Unassigned symbols")
    first = verify(x, y, groups, sizes)
    others = verify(x, y, tuple(fill), slots[: len(fill)])
    return first + others + tuple("." * n for n in slots[len(fill) :])


@cache
def order(group, x, y, size):
    extra = "".join(chr(0x100 + i) for i in range(size - len(group)))
    for arrangement in permutations(group[1:]):
        circle = group[0] + "".join(arrangement)
        for i in range(len(group)):
            deck = circle[:i] + extra + circle[i:]
            if all(t in deck * (1 + len(t)) for t in (x, y)):
                return deck.replace(extra, "." * len(extra)) if extra else deck
    raise ArithmeticError("Missing feasible cycle")


def verify(x, y, groups, sizes):
    return tuple(order(g, restrict(g, x), restrict(g, y), s) for g, s in zip(groups, sizes, strict=True))


def collect(data):
    _, x, y = next(variants(data / "raw"))
    cases = [("four", 0, 7, 4), ("five", 1, 6, 5), ("a", 0, 7, 3), ("b", 1, 6, 3), ("c", 1, 8, 3), ("d", 10, 7, 3)]
    for label, i, j, n in cases:
        for shape, groups, need in aligned(x, y, (i, j, n), label == "five"):
            short = x[:5] + "M" + x[5:] if label == "five" else x
            free = prod(range(27 - len(groups), 27))
            bare = tuple(len(g) for g in groups)
            union = pack(short, y, (*groups, *dict.fromkeys(c for c in y if c not in "".join(groups))))
            if not strict(short, y, union):
                raise ArithmeticError("Missing unrestricted completion")
            yield (
                label,
                i + 1,
                j + 1,
                n,
                shape,
                "free",
                (),
                free,
                groups,
                verify(short, y, groups, bare) + union[len(groups) :],
            )
            for code in ("z408", "z340"):
                inventory = key_counts(data / "solutions" / f"{code}-key.tsv")
                for sizes, ways in vectors(need, Counter(inventory.values())):
                    deck = complete(short, y, groups, sizes, Counter(inventory.values()), need)
                    yield label, i + 1, j + 1, n, shape, code, sizes, ways, groups, deck


def tally(raw):
    data = defaultdict(dict)
    for case, i, j, n, shape, profile, sizes, ways, _, _ in raw:
        for label in [case, "any3"] if n == 3 else [case]:
            table = data[label, profile]
            if table.setdefault((shape, sizes), ways) != ways:
                raise ArithmeticError("Inconsistent multiplicity")
    for (case, profile), table in data.items():
        yield case, profile, len({s for s, _ in table}), len(table), sum(table.values())


def analyze(data, out):
    result = list(collect(data))
    write(
        out / "classes.tsv",
        "case x y length shape profile sizes assignments groups orders",
        (
            (case, i, j, n, shape, code, "".join(map(str, sizes)), ways, ",".join(groups), ",".join(orders))
            for case, i, j, n, shape, code, sizes, ways, groups, orders in result
        ),
    )
    write(out / "profile.tsv", "case profile shapes sets assignments", tally(result))


if __name__ == "__main__":
    analyze(*map(Path, sys.argv[1:]))
