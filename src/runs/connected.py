import sys
from dataclasses import dataclass
from itertools import product
from pathlib import Path

from catalog import write
from complete import Frame
from families import realizations
from grammar import Term
from ranking import forms, ranked, read, verify

from spacing import mask


@dataclass(frozen=True)
class Joined:
    key: str
    frame: Frame
    start: int
    actual: str
    phrase: str
    count: int
    cuts: int

    @property
    def intended(self):
        return self.phrase.replace(" ", "")

    def switch(self, y, before, after):
        n = self.start
        if y[n : n + len(before)] != before:
            raise ValueError("Joined phrase does not match the text")
        return y[:n] + after + y[n + len(before) :]

    def edges(self):
        targets = Term("joined", self.phrase).edges(self.start)
        return mask({0, 32 + len(self.intended) - len(self.actual), *targets})

    def terms(self):
        pins = self.frame.pin(enumerate(self.actual, self.start))
        for x, y, demand, stock, count in realizations(self.frame, pins, self.count):
            clean = self.switch(y, self.actual, self.intended)
            yield self.key, x, y, clean, demand, stock, count

    def check(self, row, spelling):
        x, y = row["x"], row["y"]
        clean = self.switch(y, self.actual, self.intended)
        if row["scored"] != (clean if spelling == "normalized" else y) or not verify(self.frame, x, y):
            raise ValueError("Invalid full pair in joined model")
        return x, y


def literal_breaks(row, name, start):
    term = Term(name, row[name + "_name"])
    difference = len(row[name]) - len(term.text)
    for j in term.edges(0)[1:-1]:
        yield start + j + (difference if j >= int(row["position"]) else 0)
    yield start
    yield start + len(row[name])


def unpack(key, frame, row):
    positions = {k: int(row[k + "_start"]) - 1 for k in ("angle", "distance")}
    left, right = sorted(positions, key=positions.get)
    i = positions[left]
    if i + len(row[left]) + len(row["link"]) != positions[right]:
        raise ValueError("Noncontiguous joined phrase")
    actual = row[left] + row["link"] + row[right]
    phrase = " ".join((row[left + "_name"], row["required"], row[right + "_name"]))
    cuts = mask({0, 32, *literal_breaks(row, left, i), *literal_breaks(row, right, positions[right])})
    return Joined(key, frame, i, actual, phrase, int(row["readings"]), cuts)


def rows(data, root, order, pad):
    for width in (5, 6):
        f = Frame.load(data, pad, width)
        for i, r in enumerate(read(root / f"edits-{pad}-{width}.tsv"), 1):
            if r["required"] == "-":
                continue
            forward = int(r["angle_start"]) < int(r["distance_start"])
            if forward == (order == "forward"):
                yield unpack(f"{pad}{width}-{i}", f, r)


def prepare(data, base, order, pad):
    root = base / order
    root.mkdir(parents=True, exist_ok=True)
    panel = list(rows(data, base, order, pad))
    write(root / f"joined-{pad}.tsv", "id x y normalized costs stock count", (r for e in panel for r in e.terms()))
    write(
        root / f"breaks-{pad}.tsv", "id x y canonical", ((e.key, mask({0, 13}), e.cuts, e.edges()) for e in panel)
    )


def collect(data, base, order, modes):
    for pad in (0, 1):
        panel = {e.key: e for e in rows(data, base, order, pad)}
        for corpus, mode in product(("brown", "books"), modes):
            table = ranked(base / order / f"joined-{pad}-{corpus}-{mode}.tsv")
            if set(table) != set(product(panel, forms)):
                raise ValueError("Missing scored phrase")
            for (key, spelling), block in table.items():
                e = panel[key]
                if len(block) != min(e.count, 8):
                    raise ValueError("Incomplete joined rankings")
                for r in block:
                    x, y = e.check(r, spelling)
                    yield (
                        corpus,
                        mode,
                        key,
                        spelling,
                        e.start + 1,
                        e.phrase,
                        e.actual,
                        e.count,
                        r["rank"],
                        x,
                        y,
                        r["scored"],
                        y[: e.start] or "-",
                        y[e.start + len(e.actual) :] or "-",
                        r["x_log"],
                        r["scored_log"],
                        r["joint"],
                        r["nodes"],
                        r["leaves"],
                    )


if __name__ == "__main__":
    action = sys.argv[1]
    data, base = map(Path, sys.argv[2:4])
    order = sys.argv[4]
    if order not in ("forward", "reverse"):
        raise ValueError("Unknown order")
    if action == "prepare":
        prepare(data, base, order, int(sys.argv[5]))
    elif action == "report":
        header = "corpus mode id spelling start phrase actual readings rank x y scored left right x_log scored_log joint nodes leaves"
        write(base / order / "pairs.tsv", header, collect(data, base, order, sys.argv[5:]))
    else:
        raise ValueError("Unknown action")
