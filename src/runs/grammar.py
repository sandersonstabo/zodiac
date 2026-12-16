import sys
from collections import Counter
from dataclasses import dataclass
from itertools import accumulate
from pathlib import Path

from alternatives import models
from blocks import disjoint, words
from catalog import write

links = ("AND", "PLUS", "BY", "AT", "THEN", "WITH", "ON", "OF", "ALONG", "IN", "FROM", "TO", "FOR", "OR")
side = ("RADIAN", "A", "RADIANS"), ("INCH", "AN", "INCHES")


@dataclass(frozen=True)
class Term:
    kind: str
    phrase: str

    @property
    def text(self):
        return self.phrase.replace(" ", "")

    def edges(self, i):
        return tuple(accumulate(map(len, self.phrase.split()), initial=i))


@dataclass(frozen=True)
class Span:
    start: int
    term: Term

    @property
    def end(self):
        return self.start + len(self.term.text)

    def positions(self):
        return enumerate(self.term.text, self.start)


@dataclass(frozen=True)
class Wording:
    angle: Span
    distance: Span

    def order(self):
        return sorted((self.angle, self.distance), key=lambda s: s.start)

    def positions(self, link):
        yield from self.angle.positions()
        yield from self.distance.positions()
        if link not in ("-", "adjacent"):
            yield from enumerate(link, self.order()[0].end)

    def signatures(self):
        left, right = self.order()
        gap = right.start - left.end
        if gap < 0:
            raise ValueError("Overlapping terms")
        if not gap:
            yield "adjacent"
        else:
            yield "-"
            yield from (t for t in links if len(t) == gap)

    def fields(self):
        for p in (self.angle, self.distance):
            yield p.start + 1
            yield p.term.kind
            yield p.term.phrase

    def facts(self, link):
        left, right = self.order()
        return left.start, right.start - left.end, 32 - right.end, len(dict(self.positions(link)))

    def verify(self, link, y):
        return all(y[i] == c for i, c in self.positions(link))


def numbers():
    names = words(Path("src/Zodiac/Numbers/Statements.lean"))
    return (
        *names[:20],
        *(t + (" " + u if u else "") for t in names[20:-1] for u in ["", *names[1:10]]),
        "ONE HUNDRED",
    )


def expressions(index):
    single, article, plural = side[index]
    values = numbers()
    for prefix in ("ONE", article):
        yield Term("singular", f"{prefix} {single}")
    for i, name in enumerate(values):
        if i != 1:
            yield Term("integer", f"{name} {plural}")
    for prefix in (
        "HALF",
        "A HALF",
        "ONE HALF",
        f"HALF {article}",
        "A QUARTER",
        "ONE QUARTER",
        f"A QUARTER OF {article}",
        f"THREE QUARTERS OF {article}",
    ):
        yield Term("fraction", f"{prefix} {single}")
    for name in values[1:10]:
        for unit in ("HALF", "QUARTER"):
            yield Term("mixed", f"{name} AND A {unit} {plural}")
    for digit in values[:10]:
        yield Term("decimal", f"POINT {digit} {plural}")


def affordable(f, pins):
    if not pins:
        return False
    used = Counter()
    for s, c in pins.items():
        used[c] += f.cost[s]
        if used[c] > f.common[c]:
            return False
    for first, last in ((0, 25), (1, 31), (5, 13)):
        c = pins.get(f.names[f.layout.y[first]])
        if c:
            v = [pins.get(f.names[s]) for s in f.layout.y[first:last]]
            if not v.count(c) <= f.common[c] <= v.count(c) + v.count(None):
                return False
    return True


def starts(f, index, other=()):
    available = {}
    for term in expressions(index):
        length = len(term.text)
        if length not in available:
            available[length] = [
                i
                for i in range(33 - length)
                if not other or any(p.end <= i or i + length <= p.start for p in other)
            ]
        for i in available[length]:
            p = Span(i, term)
            fixed = f.pin(p.positions())
            if affordable(f, fixed) and next(f.branches(fixed), None):
                yield p


def phrases(f):
    distance = tuple(starts(f, 1))
    if not distance:
        return
    for a in starts(f, 0, distance):
        for b in distance:
            if disjoint(a.start, len(a.term.text), b.start, len(b.term.text)):
                yield Wording(a, b)


def summaries(f):
    for w in phrases(f):
        for link in w.signatures():
            fixed = f.pin(w.positions(link))
            if not affordable(f, fixed):
                if link == "-":
                    break
                continue
            count, example = f.summary(fixed)
            if not count:
                if link == "-":
                    break
                continue
            x, y = f.read(example)
            if not w.verify(link, y):
                raise ArithmeticError("Phrase mismatch")
            yield *w.fields(), link, *w.facts(link), count, x, y


def collect(data, output, selection):
    output.mkdir(exist_ok=True, parents=True)
    pad, width, profile = selection.split("-")
    f = models(data, int(pad), int(width))[profile]
    header = "angle_start angle_kind angle distance_start distance_kind distance link leading gap trailing supplied readings x y"
    write(output / f"wording-{selection}.tsv", header, summaries(f))


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
