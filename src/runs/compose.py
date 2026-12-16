import sys
from dataclasses import dataclass
from itertools import product
from pathlib import Path

from catalog import write
from complete import Frame
from families import realizations
from grammar import Span, Term, Wording
from ranking import ranked, read, verify

from spacing import mask


@dataclass(frozen=True)
class Entry:
    f: Frame
    w: Wording
    link: str
    count: int

    def terms(self):
        fixed = self.f.pin(self.w.positions(self.link))
        for x, y, cost, stock, count in realizations(self.f, fixed, self.count):
            yield x, y, y, cost, stock, count

    def edges(self):
        points = {0, 32}
        for p in self.w.order():
            points.update(p.term.edges(p.start))
        return mask(points)

    def omitted(self, y):
        fixed = dict(self.w.positions(self.link))
        return "".join(c for i, c in enumerate(y) if i not in fixed)


def recover(row, group):
    return Span(int(row[group + "_start"]) - 1, Term(row[group + "_kind"], row[group]))


def cases(data, root, pad):
    for width in (5, 6):
        f = Frame.load(data, pad, width)
        table = read(root / f"wording-{pad}-{width}-both.tsv")
        for i, row in enumerate(table):
            w = Wording(recover(row, "angle"), recover(row, "distance"))
            name = f"{pad}{width}-{i + 1:02d}"
            yield name, Entry(f, w, row["link"], int(row["readings"]))


def prepare(data, root):
    for pad in (0, 1):
        panel = dict(cases(data, root, pad))
        write(
            root / f"terms-{pad}.tsv",
            "id x y normalized costs stock count",
            ((key, *r) for key, e in panel.items() for r in e.terms()),
        )
        write(root / f"breaks-{pad}.tsv", "id x y", ((key, mask((0, 13)), e.edges()) for key, e in panel.items()))


def results(data, root, modes):
    for pad, corpus, mode in product((0, 1), ("brown", "books"), modes):
        panel = dict(cases(data, root, pad))
        rows = ranked(root / f"pairs-{pad}-{corpus}-{mode}.tsv")
        if set(rows) != {(k, "literal") for k in panel}:
            raise ArithmeticError("Missing results")
        for (k, _), group in rows.items():
            e = panel[k]
            if len(group) != min(e.count, 8):
                raise ArithmeticError("Incomplete ranking")
            for r in group:
                x, y = r["x"], r["y"]
                if y != r["scored"] or not e.w.verify(e.link, y) or not verify(e.f, x, y):
                    raise ArithmeticError("Candidate outside its class")
                yield (
                    corpus,
                    mode,
                    k,
                    *e.w.fields(),
                    e.link,
                    e.count,
                    r["rank"],
                    x,
                    y,
                    e.omitted(y),
                    r["x_log"],
                    r["y_log"],
                    r["joint"],
                    r["nodes"],
                    r["leaves"],
                )


if __name__ == "__main__":
    data, root = map(Path, sys.argv[2:4])
    if sys.argv[1] == "prepare":
        prepare(data, root)
    elif sys.argv[1] == "report":
        header = "corpus mode id angle_start angle_kind angle distance_start distance_kind distance link readings rank x y rest x_log y_log joint nodes leaves"
        write(root / "pairs.tsv", header, results(data, root, sys.argv[4:] or ["edges"]))
    else:
        raise ValueError("Unrecognized operation")
