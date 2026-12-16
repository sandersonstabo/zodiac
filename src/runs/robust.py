import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from catalog import variants, write
from profiles import collect, key_counts
from wheels import strict


def links(data):
    keys = tuple(key_counts(data / "solutions" / f"z{n}-key.tsv") for n in (408, 340))
    layers = defaultdict(lambda: defaultdict(list))
    for case, i, j, n, shape, profile, sizes, _, _, orders in collect(data):
        if n == 3 and profile != "free":
            layers[shape][profile].append((i, j, sizes, orders))
    labels = defaultdict(list)
    for c in sorted(set.intersection(*(set(k) for k in keys))):
        labels[tuple(k[c] for k in keys)].append(c)
    for shape, tables in layers.items():
        for l, r in product(tables["z408"], tables["z340"]):
            options = [labels[z] for z in zip(l[2], r[2], strict=True)]
            if any(len(labels[z]) < k for z, k in Counter(zip(l[2], r[2], strict=True)).items()):
                continue
            for names in product(*options):
                if len(set(names)) != len(names):
                    continue
                yield "".join(names[ord(c) - 65] for c in shape), names, keys, l, r


def restore(x, y, expected, names, profile, record):
    i, j, _, orders = record
    used = list(names)
    for row in orders[len(used) :]:
        used.append(next(c for c, n in sorted(profile.items()) if c not in used and n == len(row)))
    deck = dict(zip(used, orders, strict=True))
    key = {s: c for c, g in deck.items() for s in g if s != "."}
    if set(key) != set(x + y) or "".join(map(key.get, x)) != expected:
        raise ArithmeticError("Incorrect short reading")
    long = "".join(key[c] for c in y)
    if expected[i - 1 : i + 2] != long[j - 1 : j + 2]:
        raise ArithmeticError("Missing triple")
    return long


def project(x, y, short, keys):
    fixed = dict(zip(x, short, strict=True))
    if any(fixed[c] != a for c, a in zip(x, short, strict=True)):
        raise ValueError("Not a substitution")
    a, b = keys
    fresh = sorted((set(a) & set(b)) - set(short))
    common = [c for c in fresh if a[c] == b[c]]
    if len(common) < 2:
        return "-"
    repeat = next(c for c in common if a[c] == 4)
    other = next(c for c in common if c != repeat)
    fixed.update(dict.fromkeys("C9J|", repeat))
    fixed.update(dict.fromkeys("Okf8"[: a[other]], other))
    spare = "".join(c for c in y if c not in fixed)
    for letter in fresh:
        if letter in (repeat, other):
            continue
        n = min(a[letter], b[letter])
        fixed.update(dict.fromkeys(spare[:n], letter))
        spare = spare[n:]
    if spare:
        raise ArithmeticError("Insufficient leftover capacity")
    return "".join(fixed[s] for s in y)


def compatible(x, y, short, long, counts):
    assignment = dict(zip(x + y, short + long, strict=True))
    if "".join(assignment[s] for s in x + y) != short + long:
        return False
    for c in set(short + long):
        group = "".join(s for s, v in assignment.items() if v == c)
        if len(group) > counts[c]:
            return False
        extra = "".join(chr(0x200 + i) for i in range(counts[c] - len(group)))
        if not strict(x, y, [group + extra]):
            return False
    return True


def records(data):
    _, x, y = next(variants(data / "raw"))
    found = {}
    for short, names, keys, l, r in links(data):
        a, b = (restore(x, y, short, names, k, f) for k, f in zip(keys, [l, r], strict=True))
        both = project(x, y, short, keys)
        for k, t in zip(keys, [a, b], strict=True):
            if not compatible(x, y, short, t, k) or (both != "-" and not compatible(x, y, short, both, k)):
                raise ArithmeticError("Invalid full reading")
        found.setdefault(short, (l[:2], r[:2], a, b, both))
    for short, ((i, j), (k, m), a, b, both) in sorted(found.items()):
        yield short, i, j, k, m, a, b, both


if __name__ == "__main__":
    write(
        Path(sys.argv[2]) / "robust.tsv",
        "short i408 j408 i340 j340 long408 long340 common",
        records(Path(sys.argv[1])),
    )
