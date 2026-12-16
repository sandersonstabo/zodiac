import csv
import sys
from itertools import combinations
from pathlib import Path

from catalog import write
from complete import Frame, draws

from units import angle, distance


def fill(branch):
    def step(depth, free, filled):
        if depth == len(branch.missing):
            yield filled
            return
        a, tier, size = branch.missing[depth]
        possible = [s for s in free if branch.tiers[s] <= tier]
        for choice in combinations(possible, size):
            yield from step(depth + 1, [s for s in free if s not in choice], filled | dict.fromkeys(choice, a))

    yield from step(0, branch.free, branch.fixed)


def restore(row, y):
    parts = [
        (int(row[k + "_start"]) - 1, row[k + "_number"] + row[k], row[k + "_name"] + word)
        for k, word in (("angle", angle), ("distance", distance))
    ]
    for i, observed, clean in sorted(parts, reverse=True):
        if y[i : i + len(observed)] != observed:
            raise ArithmeticError("Fixed letters changed")
        y = y[:i] + clean + y[i + len(observed) :]
    return y


def pin(f, row):
    a = int(row["angle_start"]) - 1
    b = int(row["distance_start"]) - 1
    return f.pin(
        (
            *enumerate(row["angle_number"] + row["angle"], a),
            *enumerate(row["distance_number"] + row["distance"], b),
        )
    )


def expand(f, row):
    for x, y, demand, stock, per in realizations(f, pin(f, row), int(row["readings"])):
        yield x, y, restore(row, y), demand, stock, per


def realizations(f, fixed, count):
    written = 0
    for branch in f.branches(fixed):
        per = draws(
            branch.stock,
            branch.taken,
            list(branch.short.values()),
            len(branch.free) - sum(n for _, _, n in branch.missing),
        )
        stock = "".join(str(branch.stock[chr(65 + i)]) for i in range(26))
        total = 0
        for partial in fill(branch):
            unused = [s for s in f.blocks if s not in partial]
            variables = {s: chr(97 + i) for i, s in enumerate(unused)}
            key = partial | variables
            demand = "".join(str(f.cost[s]) for s in unused)

            def literal(seq, key=key):
                return "".join(key[f.names[s]] for s in seq)

            x, y = literal(f.layout.x), literal(f.layout.y)
            yield x, y, demand or "-", stock, per
            total += per
        if total != branch.count:
            raise ArithmeticError("Incorrect closure multiplicity")
        written += total
    if written != count:
        raise ArithmeticError("Wrong number of readings")


def records(data, path):
    for pad, n in ((0, 5), (0, 6), (1, 5), (1, 6)):
        f = Frame.load(data, pad, n)
        with (path / f"blocks-{pad}-{n}.tsv").open() as file:
            for i, row in enumerate(csv.DictReader(file, delimiter="\t"), 1):
                for part in expand(f, row):
                    yield f"{pad}{n}-{i}", *part


if __name__ == "__main__":
    data, path, out = map(Path, sys.argv[1:])
    write(out, "id x y normalized costs stock count", records(data, path))
