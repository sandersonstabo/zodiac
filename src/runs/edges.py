import sys
from functools import cache
from itertools import combinations, product
from pathlib import Path

from catalog import variants, write
from copied import changes, conflicts, letters
from flips import indexes, select
from panels import focus
from ranking import read
from templates import final
from transfer import routes
from whole import problems, repeated

forms = (*focus, "SEVENCYFOURINCHESANDEIGHTRADIANS")
names = ("plus", "four", "reduced", "ninety", "spelling")
pairs = list(combinations(range(34), 2))
number = {p: i for i, p in enumerate(pairs)}


@cache
def compatible(y, w, literal):
    return tuple(
        (e.action, e.site)
        for e in changes(y)
        if len(e.signs) == len(w) and (not literal or e.action == "same") and not problems(w, repeated(e.signs))
    )


def shape(u):
    s = set(c for c in u if u.count(c) > 1)
    return "".join(c if c in s else chr(0x100 + i) for i, c in enumerate(u))


def modifications(u, e, i, x, w):
    if e == "same":
        yield u
    elif e == "drop":
        yield u[: i - 1] + u[i:]
    elif e == "swap":
        yield u[: i - 1] + u[i - 1 : i + 1][::-1] + u[i + 1 :]
    elif e == "replace":
        k = letters(u[: i - 1] + "~" + u[i:], w)
        for b in dict.fromkeys("~" + x + u):
            if b != u[i - 1] and k.get(b, w[i - 1]) == w[i - 1]:
                yield u[: i - 1] + b + u[i:]
    else:
        raise ValueError("Unexpected edit")


@cache
def limits(x, short, u, index):
    w = forms[index]
    candidates = compatible(shape(u), w, index == 4)
    level = int(bool(candidates))
    for e, i in candidates:
        for v in modifications(u, e, i, x, w):
            k = letters(v, w)
            if k is None:
                raise ValueError("Invalid edit")
            if conflicts("", v, k):
                continue
            level = 2
            if not conflicts(x, v, k) and not conflicts(short, v, k):
                return 3
    return level


def identify(order, y):
    return [(u, sum(1 << number[g] for g in positions)) for u, positions in routes(order, y).items()]


def examine(x, y):
    for flags in product((False, True), repeat=9):
        name = "".join(str(int(b)) for b in flags)
        order = indexes(final, flags)
        short = select(x, [i for i in order if i < len(x)])
        guards = identify(order, y)
        for index in range(len(forms)):
            sets = [0, 0, 0]
            for u, bits in guards:
                for j in range(limits(x, short, u, index)):
                    sets[j] |= bits
            yield name, names[index], sets


def save(data, previous, out):
    _, x, y = next(variants(data / "raw"))
    check = {
        r["flags"]: r
        for r in read(previous / "control.tsv")
        if r["mode"] == "both" and r["scope"] == "all" and r["turn"] == r["seen"] == "0"
    }
    masks = {0: 0}
    rows = []
    for flags, name, sets in examine(x, y):
        if flags in check and name != "spelling" and int(check[flags][name]) != int(bool(sets[-1])):
            raise ValueError("Six-reversal control disagrees")
        labels = [masks.setdefault(p, len(masks)) for p in sets]
        rows.append(
            (flags, name, int(flags[0] == "1" and flags[7:] == "10"), *(p.bit_count() for p in sets), *labels)
        )
    out.mkdir(exist_ok=True, parents=True)
    write(out / "flags.tsv", "flags source predicted functional y both substitutionGaps yGaps jointGaps", rows)
    write(
        out / "gaps.tsv",
        "group size pairs",
        (
            (
                i,
                m.bit_count(),
                " ".join(f"{p + 1},{q + 1}" for j, (p, q) in enumerate(pairs) if (m >> j) & 1) or "-",
            )
            for m, i in masks.items()
        ),
    )


if __name__ == "__main__":
    save(*map(Path, sys.argv[1:]))
