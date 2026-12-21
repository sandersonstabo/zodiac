import sys
from dataclasses import dataclass, replace
from pathlib import Path

from catalog import write
from complete import Frame
from grammar import Span, affordable, expressions, phrases, starts

from units import changes


@dataclass(frozen=True)
class Piece:
    target: Span
    actual: str

    @property
    def start(self):
        return self.target.start

    @property
    def end(self):
        return self.start + len(self.actual)

    def fields(self):
        return self.start + 1, self.target.term.phrase, self.actual


def exact(span):
    return Piece(span, span.term.text)


@dataclass(frozen=True)
class Variant:
    angle: Piece
    distance: Piece
    relation: str
    text: str
    part: str
    kind: str
    site: int

    @property
    def gap(self):
        return max(self.angle.start, self.distance.start) - min(self.angle.end, self.distance.end)

    def positions(self):
        a, b = self.angle, self.distance
        yield from enumerate(a.actual, a.start)
        yield from enumerate(b.actual, b.start)
        if self.relation:
            if len(self.text) != self.gap:
                raise ValueError("Connector does not fit the gap")
            yield from enumerate(self.text, min(a.end, b.end))

    def fields(self):
        return (
            *self.angle.fields(),
            *self.distance.fields(),
            self.gap,
            self.relation or "-",
            self.text or "-",
            self.part,
            self.kind,
            self.site,
        )


joins = ("AND", "PLUS")


def alternatives(f, index):
    intact = tuple(starts(f, 1 - index))
    part = ("angle", "distance")[index]
    options = {}
    for term in expressions(index):
        for kind, pos, w in changes(term.text):
            n = len(w)
            if n not in options:
                options[n] = [
                    (i, others)
                    for i in range(33 - n)
                    if (others := tuple(p for p in intact if p.end <= i or i + n <= p.start))
                ]
            for i, others in options[n]:
                if f.pin(enumerate(w, i)) is None:
                    continue
                piece = Piece(Span(i, term), w)
                for p in others:
                    a, b = (piece, exact(p)) if index == 0 else (exact(p), piece)
                    yield Variant(a, b, "", "", part, kind, pos)


def term_edits(f):
    for index in (0, 1):
        for v in alternatives(f, index):
            pins = f.pin(v.positions())
            if not affordable(f, pins):
                continue
            yield v
            for link in joins:
                if v.gap == len(link):
                    yield replace(v, relation=link, text=link)


def connector_edits(f):
    for w in phrases(f):
        left, right = w.order()
        gap = right.start - left.end
        if gap < 2 or gap > 5:
            continue
        fixed = f.pin(w.positions("-"))
        if not affordable(f, fixed) or not next(f.branches(fixed), None):
            continue
        for link in joins:
            for kind, pos, s in changes(link):
                if gap == len(s):
                    yield Variant(exact(w.angle), exact(w.distance), link, s, "join", kind, pos)


def swap_edge(p, s, after):
    if after:
        if p[-1] == s[0]:
            return None
        return p[:-1] + s[0], p[-1] + s[1:]
    if p[0] == s[-1]:
        return None
    return s[-1] + p[1:], s[:-1] + p[0]


def across(f):
    for index in (0, 1):
        intact = tuple(starts(f, 1 - index))
        for after in (True, False):
            for link in joins:
                for term in expressions(index):
                    swapped = swap_edge(term.text, link, after)
                    if swapped is None:
                        continue
                    w, s = swapped
                    for p in intact:
                        i = p.start - len(s) - len(w) if after else p.end + len(s)
                        if i < 0 or i + len(w) > 32:
                            continue
                        piece = Piece(Span(i, term), w)
                        a, b = (piece, exact(p)) if index == 0 else (exact(p), piece)
                        site = i + len(w) if after else i
                        yield Variant(a, b, link, s, "boundary", "swap", site)


def surviving(frame, v):
    pins = frame.pin(v.positions())
    if affordable(frame, pins):
        n, example = frame.summary(pins)
        if n:
            x, y = frame.read(example)
            if not all(y[i] == c for i, c in v.positions()):
                raise ArithmeticError("Invalid witness")
            return n, x, y
    return None


def enumerate_edits(data, output, pad, width):
    output.mkdir(exist_ok=True, parents=True)
    all_terms = Frame.load(data, pad, width)

    def panel():
        for generate in (term_edits, connector_edits, across):
            for v in generate(all_terms):
                t = surviving(all_terms, v)
                if t:
                    yield *v.fields(), *t

    header = "angle_start angle_name angle distance_start distance_name distance gap required link changed kind position readings x y"
    write(output / f"edits-{pad}-{width}.tsv", header, panel())


if __name__ == "__main__":
    enumerate_edits(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
