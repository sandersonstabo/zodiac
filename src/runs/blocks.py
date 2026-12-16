import re
import sys
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from catalog import write
from complete import Frame

from units import angle, changes, distance, show


@dataclass(frozen=True)
class Block:
    name: str
    unit: str
    number: str
    term: str
    kind: str
    changed: str
    position: int

    @property
    def text(self):
        return self.number + self.term

    @property
    def length(self):
        return len(self.number) + len(self.term)


def words(table):
    text = table.read_text().split("def names", 1)[1].split("def before", 1)[0]
    names = re.findall('"([A-Z]+)"', text)
    if len(names) != len(set(names)) or len(names) != 29:
        raise ValueError("Unrecognized spellings")
    return names


def readings(names, unit, alter):
    for name in names:
        if not alter:
            yield Block(name, unit, name, unit, "exact", "-", 0)
            continue
        for op, pos, actual in changes(name):
            yield Block(name, unit, actual, unit, op, "number", pos)
        for op, pos, actual in changes(unit):
            yield Block(name, unit, name, actual, op, "unit", pos)


def disjoint(i, n, j, m):
    return i + n <= j or j + m <= i


def starts(f, names, unit, alter, other=None):
    valid = {}
    for b in readings(names, unit, alter):
        if b.length not in valid:
            valid[b.length] = [
                i
                for i in range(33 - b.length)
                if other is None or any(disjoint(i, b.length, j, o.length) for j, o in other)
            ]
        for i in valid[b.length]:
            if f.pin(enumerate(b.text, i)) is not None:
                yield i, b


def masks(f, names):
    literals = {u: list(starts(f, names, u, False)) for u in (angle, distance)}
    for u, v in ((angle, distance), (distance, angle)):
        standard = literals[v]
        for alter in (False, True) if u == angle else (True,):
            valid = {}
            for i, b in starts(f, names, u, alter, standard):
                shape = i, b.length
                if shape not in valid:
                    valid[shape] = [(j, a) for j, a in standard if disjoint(i, b.length, j, a.length)]
                for j, a in valid[shape]:
                    r, t = (i, j) if u == angle else (j, i)
                    x, y = (b, a) if u == angle else (a, b)
                    pins = f.pin((*enumerate(x.text, r), *enumerate(y.text, t)))
                    if pins is not None:
                        yield (
                            (
                                b.kind,
                                u if alter else "-",
                                b.changed,
                                b.position,
                                r + 1,
                                t + 1,
                                x.name,
                                x.number,
                                x.term,
                                y.name,
                                y.number,
                                y.term,
                            ),
                            tuple(sorted(pins.items())),
                        )


def verified(f, names):
    @lru_cache(30000)
    def result(key):
        complete = list(f.branches(dict(key)))
        if not complete:
            return None
        total = sum(b.count for b in complete)
        triples = {tuple(b.fixed[s] for s in "AO9") for b in complete}
        letters = [show({t[i] for t in triples}) for i in range(3)]
        return total, len(triples), *letters, *f.read(complete[0])

    for info, key in masks(f, names):
        outcome = result(key)
        if outcome:
            yield (*info, *outcome)


def collect(data, dest, pad, n):
    frame = Frame.load(data, pad, n)
    names = words(Path("src/Zodiac/Numbers/Statements.lean"))
    dest.mkdir(parents=True, exist_ok=True)
    write(
        dest / f"blocks-{pad}-{n}.tsv",
        "kind side changed position angle_start distance_start angle_name angle_number angle distance_name distance_number distance readings triples C O nine X Y",
        verified(frame, names),
    )


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
