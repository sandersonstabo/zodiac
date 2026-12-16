import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import pairwise, product
from pathlib import Path

from catalog import write
from complete import Frame
from grammar import Span, Wording, expressions
from holes import Source


@dataclass(frozen=True)
class Projection:
    distinct: int
    gaps: tuple[int, ...]

    @staticmethod
    def read(text):
        positions = defaultdict(list)
        for i, c in enumerate(text):
            positions[c].append(i)
        gaps = tuple(j - i for group in positions.values() for i, j in pairwise(group))
        return Projection(len(positions), gaps)

    def valid(self, n):
        return self.distinct <= n and all(d == n for d in self.gaps)

    def possible(self):
        return self.valid(self.distinct)


def passage(signs, key):
    text = defaultdict(str)
    for s in signs:
        text[key[s]] += s
    return {a: Projection.read(w) for a, w in sorted(text.items())}


def failures(reading, profiles):
    def bad(test):
        return "".join(c for c, v in reading.items() if test(c, v)) or "-"

    def exceeds(c, v):
        return any(v.distinct > p[c] for p in profiles)

    def rejected(c, v):
        return any(not v.valid(p[c]) for p in profiles)

    free = bad(lambda _, v: not v.possible())
    missing = bad(exceeds)
    partial = bad(lambda c, v: not v.gaps and exceeds(c, v))
    gap = bad(lambda c, v: v.gaps and rejected(c, v))
    whole = bad(rejected)
    return free, missing, partial, gap, whole


def controls(data):
    for name in ("z408", "z340"):
        source = Source.load(data, name)
        yield name, source.signs, source.key
        if name == "z340":
            raw = "".join((data / "raw" / "z340.txt").read_text().split())
            yield "printed", raw, source.key


def sequences(data):
    for name, text, key in controls(data):
        for i in range(len(text) - 31):
            signs = text[i : i + 32]
            counts = Counter(signs)
            shape = int(len(counts) == 29 and max(counts.values()) == 2)
            spec = name, i + 1, shape, len(counts), max(counts.values())
            yield spec, passage(signs, key)


def models(data, pad):
    f = Frame.load(data, pad, 0, paired=False)
    a, b = f.profiles
    return {"408": Frame(f.layout, a, a), "340": Frame(f.layout, b, b), "both": f}


def groups(data):
    profiles = {(pad, k): f.profiles for pad in range(2) for k, f in models(data, pad).items()}
    for spec, reading in sequences(data):
        for (pad, k), p in profiles.items():
            yield *spec, pad, k, *failures(reading, p)


def independent(positions):
    last = 0
    taken = 0
    for i in sorted(positions):
        if i > last:
            taken += 1
            last = i + 31
    return taken


def coverage(rows):
    by = defaultdict(list)
    for name, i, shape, _, _, pad, k, *bad in rows:
        for sample in ("all", "match") if shape else ("all",):
            by[name, sample, pad, k].append((i, bad))
    for (name, sample, pad, k), items in by.items():
        passed = [[i for i, bad in items if bad[j] == "-"] for j in range(5)]
        one, two = (sum(len(bad[-1]) <= n for _, bad in items) for n in (1, 2))
        yield (
            name,
            sample,
            pad,
            k,
            len(items),
            independent(i for i, _ in items),
            *map(len, passed),
            one,
            two,
            independent(passed[-1]),
        )


def placed():
    for a, b, link in product(expressions(0), expressions(1), ("AND", "PLUS")):
        for j in range(33 - len(a.text + b.text + link)):
            yield Wording(Span(j, a), Span(j + len(a.text + link), b)), link
            yield Wording(Span(j + len(b.text + link), a), Span(j, b)), link


def connected(data):
    frames = {(pad, k): f for pad in range(2) for k, f in models(data, pad).items()}
    for w, link in placed():
        letters = list(w.positions(link))
        for (pad, k), f in frames.items():
            fixed = f.pin(letters)
            if not fixed:
                continue
            n, first = f.summary(fixed)
            if n:
                _, y = f.read(first)
                if not w.verify(link, y):
                    raise ArithmeticError("Lost a letter")
                yield pad, k, *w.fields(), link, n, y


def collect(data, out):
    out.mkdir(exist_ok=True, parents=True)
    rows = list(groups(data))
    write(
        out / "windows.tsv",
        "source start match distinct maximum pad model free capacity no_repeat repeated whole",
        rows,
    )
    write(
        out / "coverage.tsv",
        "source sample pad model windows disjoint free capacity no_repeat repeated whole one two disjoint_whole",
        coverage(rows),
    )
    write(
        out / "connected.tsv",
        "pad model angle_start angle_kind angle distance_start distance_kind distance link readings y",
        connected(data),
    )


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path(sys.argv[2]))
