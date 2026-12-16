import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

from catalog import variants as signs
from catalog import write
from copied import conflicts, letters
from flips import historic, indexes, observed, omit, orientations, select, shape
from whole import problems, repeated, terms, variants

primary = {(32, 33): "left", (17, 33): "center", (17, 18): "right"}


def routes(order, y):
    rows = defaultdict(list)
    for holes in combinations(range(34), 2):
        rows[select(y, omit(order, holes))].append(holes)
    return rows


def pool(forms, pairs):
    rows = defaultdict(list)
    for s in forms:
        for v, e, i in variants(s, pairs):
            rows[v].append((s, e, i))
    return rows


def openings(x, short, y, u, w):
    k = letters(u, w)
    if k is None:
        raise ValueError("Not a functional assignment")
    codes = (("", u), (x, u), (short, u), ("", y), (x, y))
    return ("".join(k[c] for c in y), shape(x, k), shape(short, k), *(conflicts(t, z, k) or "-" for t, z in codes))


class Selection:
    def __init__(self, x, short):
        self.tokens = (x, short)
        self.masks = defaultdict(set)
        self.exact = Counter()

    def include(self, why, values, exact):
        for s, t in zip(self.tokens, values[1:3], strict=True):
            if t == "-":
                raise ValueError("Unexpected punctuation")
            self.masks[s, t].add(why)
            self.exact[s, t] += int(exact)

    def save(self, out):
        write(
            out / "patterns.tsv",
            "mask exactSources signs reason",
            ((m, self.exact[s, m], s, ",".join(sorted(why))) for (s, m), why in sorted(self.masks.items())),
        )


def transferred(x, short, y, orders, forms, out, selection):
    geometries = []
    repairs = {}
    keys = []
    histories = []
    for u, gaps in sorted(orders.items()):
        assigned = [primary[g] for g in gaps if g in primary]
        role = ",".join(assigned) or "-"
        p = repeated(u)
        if p not in repairs:
            repairs[p] = pool(forms, p)
        entries = repairs[p]
        counts = Counter()
        for w, paths in sorted(entries.items()):
            a = openings(x, short, y, u, w)
            keys.append((role, u, w, *a))
            exact = any(e == "exact" for _, e, _ in paths)
            for s, e, i in paths:
                histories.append((u, w, s, e, i))
            for name, f in zip(["y", "both", "projected", "ink", "bothInk"], a[3:], strict=True):
                counts[name] += f == "-"
            counts["joint"] += a[4] == "-" and a[5] == "-"
            counts["robust"] += a[4] == "-" and a[5] == "-" and a[7] == "-"
            counts["exact"] += exact
            counts["cases"] += len(paths)
            if exact or assigned or a[3] == "-" or a[7] == "-":
                selection.include(role if assigned else "other", a, exact)
        geometries.append(
            (
                u,
                role,
                len(gaps),
                " ".join(f"{i + 1},{j + 1}" for i, j in gaps),
                " ".join(f"{i + 1},{j + 1}" for i, j in p),
                len(entries),
                *(
                    counts[field]
                    for field in ("cases", "exact", "y", "both", "projected", "ink", "bothInk", "joint", "robust")
                ),
            )
        )
    write(
        out / "orders.tsv",
        "order role placements holes pairs readings histories exact y both projected ink bothInk joint robust",
        geometries,
    )
    write(
        out / "physical.tsv",
        "role order reading key mask short yFailed bothFailed projectedFailed inkFailed bothInkFailed",
        keys,
    )
    write(out / "histories.tsv", "order reading source operation site", histories)


def literal(x, short, y, forms, out, selection):
    counts = Counter()
    matches = []
    for w, phrase in forms.items():
        if len(w) != 32:
            continue
        words = phrase.split()
        n = len(words)
        counts[n, "sources"] += 1
        starts = ends = None
        if n <= len(historic):
            starts = indexes(words, historic[:n])
            ends = indexes(words, historic[-n:])
        for r in orientations(words):
            counts[n, "choices"] += 1
            u = select(y, r)
            if problems(w, repeated(u)):
                continue
            a = openings(x, short, y, u, w)
            counts[n, "exact"] += 1
            counts[n, "prefix"] += r == starts
            counts[n, "suffix"] += r == ends
            selection.include("word", a, True)
            matches.append((phrase, u, w, int(r == starts), int(r == ends), *a))
    write(
        out / "word.tsv",
        "phrase order reading prefix suffix key mask short yFailed bothFailed projectedFailed inkFailed bothInkFailed",
        matches,
    )
    write(
        out / "alignments.tsv",
        "words sources choices exact prefix suffix",
        (
            (n, *(counts[n, f] for f in ("sources", "choices", "exact", "prefix", "suffix")))
            for n in sorted({k for k, _ in counts})
        ),
    )


def collect(data, out):
    out.mkdir(parents=True, exist_ok=True)
    _, x, y = next(signs(data / "raw"))
    order = observed(data)
    short = select(x, [i for i in order if i < len(x)])
    selection = Selection(x, short)
    forms = {f.replace(" ", ""): f for f in terms()}
    transferred(x, short, y, routes(order, y), forms, out, selection)
    literal(x, short, y, forms, out, selection)
    selection.save(out)


if __name__ == "__main__":
    collect(*map(Path, sys.argv[1:]))
