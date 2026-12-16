import sys
from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path
from string import ascii_uppercase

from catalog import write
from complete import Frame
from families import pin
from ranking import read

from units import angle, distance

sequence = "ANz0MKE["
operations = ("substitution", "swap", "deletion", "insertion")
sides = (angle, distance)
labels = (
    "literal",
    *(f"{side}.{kind}" for side, kind in product(sides, operations)),
    *(f"{side}.{i + 1}.{c}" for side in sides for i, c in enumerate(side)),
    "blocks",
    *(f"blocks.{side}.{part}.{kind}" for side, part, kind in product(sides, ("unit", "number"), operations)),
)


@cache
def letters(group):
    return sum(1 << (ord(c) - 65) for c in group)


def domains(frame, branch):
    taken = branch.taken
    free = {
        n: letters("".join(c for c, v in branch.stock.items() if v >= n and c not in taken))
        for n in set(branch.short.values())
    }
    return tuple(letters(branch.fixed[s]) if s in branch.fixed else free[branch.short[s]] for s in sequence)


def projected(frame, fixed):
    for branch in frame.branches(fixed):
        yield sum(mask << (26 * i) for i, mask in enumerate(domains(frame, branch)))


def compact(values):
    kept = []
    for v in sorted(values, key=lambda v: (-v.bit_count(), v)):
        if all(v & prior != v for prior in kept):
            kept.append(v)
    return kept


def events(row, numbered):
    if numbered:
        if row["kind"] == "exact":
            yield "blocks"
        else:
            yield ".".join(("blocks", row["side"], row["changed"], row["kind"]))
    elif row["operation"] == "exact":
        yield "literal"
    else:
        side = row["source"]
        yield f"{side}.{row['operation']}"
        if row["operation"] == "substitution":
            i = int(row["position"])
            yield f"{side}.{i}.{side[i - 1]}"


def placements(path, pad, width):
    for table, numbered in (("words", False), ("blocks", True)):
        for row in read(path / f"{table}-{pad}-{width}.tsv"):
            if row.get("operation") == "empty":
                continue
            if not numbered:
                row = row | {"angle_number": "", "distance_number": ""}
            yield tuple(events(row, numbered)), row


def products(frame, rows):
    masks = defaultdict(set)
    for names, row in rows:
        values = set(projected(frame, pin(frame, row)))
        if not values:
            raise ValueError("No survivors")
        for name in names:
            masks[name].update(values)
    merged = defaultdict(int)
    for i, name in enumerate(labels):
        for value in compact(masks[name]):
            merged[value] |= 1 << i
    if masks.keys() - set(labels):
        raise ValueError("Unclassified changes")
    return dict(merged)


def accepts(pattern, short):
    return all(pattern >> (26 * i + ord(c) - 65) & 1 for i, c in enumerate(short))


def match(products, short):
    flags = 0
    for p, mask in products.items():
        if accepts(p, short):
            flags |= mask
    return flags


@dataclass(frozen=True)
class Table:
    start: int
    rows: tuple

    def apply(self, short):
        if len(short) != 8 or len(set(short)) != 8 or not set(short) <= set(ascii_uppercase):
            raise ValueError("Expected eight distinct letters")
        state = self.start
        for c in short:
            state = self.rows[state][ord(c) - 65]
        return state


def compile_sets(masks):
    width = len(masks)
    terms = list(masks.values())
    arcs = [
        [sum(1 << j for j, p in enumerate(masks) if p >> (26 * c + i) & 1) for i in range(26)] for c in range(8)
    ]
    states = [(0,) * 26]
    index = {}

    @cache
    def walk(q, keep):
        if not keep:
            return 0
        if q == 8:
            flag = 0
            while keep:
                j = keep & -keep
                flag |= terms[j.bit_length() - 1]
                keep ^= j
            return flag
        targets = tuple(walk(q + 1, keep & column) for column in arcs[q])
        key = (q, targets)
        if key not in index:
            index[key] = len(states)
            states.append(targets)
        return index[key]

    start = walk(0, (1 << width) - 1)
    walk.cache_clear()
    return Table(start, tuple(states))


def load(path):
    rows = tuple(tuple(map(int, row.values())) for row in read(path))
    return Table(len(rows) - 1, rows)


def mark(path, frame, pad, n, dest):
    patterns = products(frame, placements(path, pad, n))
    table = compile_sets(patterns)
    if table.start != len(table.rows) - 1:
        raise ValueError("Missing root")
    write(
        dest / f"domains-{pad}-{n}.tsv",
        "flags " + " ".join(sequence),
        (
            (flags, *("".join(c for c in ascii_uppercase if p >> (26 * i + ord(c) - 65) & 1) for i in range(8)))
            for p, flags in patterns.items()
        ),
    )
    write(dest / f"states-{pad}-{n}.tsv", " ".join(ascii_uppercase), table.rows)
    print(pad, n, len(patterns), len(table.rows), flush=True)


if __name__ == "__main__":
    data, path, dest = map(Path, sys.argv[1:])
    dest.mkdir(exist_ok=True, parents=True)
    write(dest / "labels.tsv", "index event", enumerate(labels))
    for pad, n in product((0, 1), (5, 6)):
        mark(path, Frame.load(data, pad, n), pad, n, dest)
