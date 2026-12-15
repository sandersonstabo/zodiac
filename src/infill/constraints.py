import csv
from collections import Counter
from dataclasses import dataclass, replace
from functools import cached_property
from itertools import combinations, product
from math import prod
from pathlib import Path
from string import ascii_uppercase

LETTERS = frozenset(ascii_uppercase)
BORROW = frozenset("FM")


def raw(length):
    word = "".join(Path(f"data/raw/z{length}.txt").read_text().split())
    if len(word) != length:
        raise ValueError("Unexpected number of signs")
    return word


def conflicts(signs):
    return {
        (a, b) for a in set(signs) for b in set(signs)
        if a != b and a * 2 in "".join(c for c in signs if c in (a, b))
    }


def merge(left, right):
    result = []
    for a, b in zip(left, right, strict=True):
        if a != b and "." not in (a, b):
            return None
        result.append(b if a == "." else a)
    return "".join(result)


@dataclass(frozen=True)
class Case:
    radians: int
    inches: int
    visible: str
    printed: str

    @property
    def borrow(self):
        return self.inches not in (11, 12)

    @cached_property
    def signs(self):
        i = self.inches + 3
        return self.printed[:i] + "0" + self.printed[i + 1:]

    def constrain(self, pattern):
        common = merge(self.visible, pattern)
        return None if common is None else replace(self, visible=common)

    @cached_property
    def anchored(self):
        if len(self.visible) != 32 or set(self.visible) - LETTERS - {"."}:
            raise ValueError("Expected a 32-character letter mask")
        values = {"[": "U", "A": "A", "M": "N", "z": "R", "0": "E"}
        if self.inches != 23:
            values["E"] = "L"
        supplied = list(zip(self.signs, self.visible, strict=True))
        for start, unit in ((self.radians, "RADIANS"), (self.inches, "INCHES")):
            supplied.extend(zip(self.signs[start - 1:start - 1 + len(unit)], unit, strict=True))
        for sign, letter in supplied:
            if letter == ".":
                continue
            if (sign == "0") != (letter == "E") or values.setdefault(sign, letter) != letter:
                return None
        return values

    def rows(self):
        if self.anchored is None:
            return
        counts = Counter(self.signs)
        repeated = tuple(s for s, n in counts.items() if n > 1)
        options = LETTERS - set("DE") - ({"L"} if self.inches == 23 else set())
        candidates = []
        for s in repeated:
            letters = options & {self.anchored[s]} if s in self.anchored else options
            candidates.append(sorted(letters))
        edges = conflicts(self.signs)
        if any(a not in repeated for a, b in edges):
            raise ValueError("Invalid conflict projection")
        for choice in product(*candidates):
            if BORROW.issubset(choice):
                continue
            fixed = self.anchored | dict(zip(repeated, choice, strict=True))
            excluded = {sign: set() for sign in counts}
            for a, b in edges:
                excluded[b].add(fixed[a])
            if any(fixed[s] in excluded[s] for s in fixed):
                continue
            allowed = {s: frozenset(fixed[s]) if s in fixed else LETTERS - {"E"} - excluded[s]
                       for s in counts}
            yield Row(tuple(allowed[s] for s in self.signs))

    def sizes(self):
        rows = list(self.rows())
        total = sum(row.size() for row in rows)
        absent = sum(row.size(BORROW) for row in rows)
        return len(rows), total, total - absent if self.borrow else total


@dataclass(frozen=True)
class Row:
    choices: tuple[frozenset[str], ...]

    def size(self, excluded=frozenset()):
        return prod(len(letters - excluded) for letters in self.choices)

    def accepts(self, text):
        return all(c in letters for c, letters in zip(text, self.choices, strict=True))


def placements():
    signs = raw(32)
    with Path("research/results/misprint/forced.tsv").open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            yield Case(int(row["radians"]), int(row["inches"]), row["plain"], signs)


def intersections(cases):
    for left, right in combinations(cases, 2):
        if left.inches == right.inches:
            joint = left.constrain(right.visible)
            if joint is not None:
                yield joint, right.radians


def counts():
    cases = list(placements())
    summary = Counter()
    print("set", "radians", "inches", "also", "rows", "uppercase", "inventory", "mask", sep="\t")

    def report(tag, case, also="-"):
        rows, total, stock = case.sizes()
        print(tag, case.radians, case.inches, also, rows, total, stock, case.visible, sep="\t")
        for i, value in enumerate((total, stock)):
            summary[tag, i] += value

    for case in cases:
        report("unit", case)
    for joint, also in intersections(cases):
        report("overlap", joint, also)
        for third in cases:
            if third.inches == joint.inches and third.radians not in (joint.radians, also):
                if joint.constrain(third.visible) is not None:
                    raise ValueError("Triple intersection requires inclusion-exclusion")
    for case in cases:
        with_phrase = case.constrain("." * 5 + "YOUAND" + "." * 21)
        if with_phrase is not None:
            report("youand", with_phrase)
    for kind in ("unit", "youand"):
        totals = [summary[kind, i] - (summary["overlap", i] if kind == "unit" else 0) for i in (0, 1)]
        print(kind + "_union", "-", "-", "-", "-", *totals, "-", sep="\t")


if __name__ == "__main__":
    counts()
