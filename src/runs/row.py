import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import permutations, product
from pathlib import Path
from string import ascii_uppercase

from catalog import variants, write
from copied import conflicts, letters
from grammar import Term, expressions
from whole import problems, repeated

suffix = "ALONGTHERADIANS"
directions = ((1, 1), (1, -1), (-1, 1), (-1, -1))
routes = ("ff", "fr", "rf", "rr")
links = ("", "AND", "PLUS", "&", "+")


@dataclass(frozen=True)
class Source:
    left: Term
    join: str
    right: Term

    @property
    def phrase(self):
        return " ".join(filter(None, [self.left.phrase, self.join, self.right.phrase]))

    @property
    def text(self):
        return self.left.text + self.join + self.right.text

    @property
    def abbreviated(self):
        return any(p.phrase.rsplit(" ", 1)[-1] in {"IN", "IN."} for p in (self.left, self.right))

    @property
    def style(self):
        return (
            "digits"
            if "digits" in (self.left.kind, self.right.kind)
            else ("letters" if self.text.isalpha() else "marks")
        )


def quantities(index):
    yield from expressions(index)
    for i in range(101):
        unit = ("RADIAN", "INCH")[index] if i == 1 else ("RADIANS", "INCHES")[index]
        yield Term("digits", f"{i} {unit}")


def distances():
    for t in quantities(1):
        lead = t.phrase.rsplit(" ", 1)[0]
        yield t
        yield Term(t.kind, lead + " IN")
        yield Term(t.kind, lead + " IN.")


def sources():
    bysize = defaultdict(list)
    for d in distances():
        bysize[len(d.text)].append(d)
    for a, c in product(quantities(0), links):
        for d in bysize[17 - len(c) - len(a.text)]:
            yield Source(a, c, d)
            yield Source(d, c, a)


def route(a, b, f, g):
    return a[::f] + b[::g]


def repairs(text, pairs):
    bad = problems(text, pairs)
    if len(bad) > 1:
        return
    if not bad:
        yield text, 0
        return
    p, q = bad[0]
    for i, j in ((p, q), (q, p)):
        yield text[:i] + text[j] + text[i + 1 :], i + 1


def patterns(x, y, w, directions):
    f, g = directions
    u = route(y[:17], y[17:], f, g)
    given = w[0:17] + suffix
    for v, i in repairs(given, repeated(u)):
        k = letters(u, v)
        if not k:
            raise ValueError("Inconsistent key")
        partial = "".join(k.get(c, "?") for c in x)
        clean = all(a == "?" or a in ascii_uppercase for a in partial)
        yield (
            i,
            v,
            partial,
            int(clean),
            conflicts("", u, k) or "-",
            conflicts(x, u, k) or "-",
            conflicts(x, y, k) or "-",
        )


def table(x, y, forms):
    counts = Counter()
    rows = []
    original = repeated(y)
    if set(original) != {(0, 25), (1, 31), (5, 13)}:
        raise ValueError("Expected pair layout")
    for w in sorted(forms):
        for name, (f, g) in zip(routes, directions, strict=True):
            text = route(w, suffix, f, g)
            n = len(problems(text, original))
            for src in forms[w]:
                counts[(name, src.style, int(src.abbreviated), n)] += 1
            if n > 1:
                continue
            for row in patterns(x, y, w, (f, g)):
                for src in forms[w]:
                    rows.append((name, src.style, int(src.abbreviated), src.phrase, src.join or "-", *row))
    return counts, rows


def trials(forms):
    buckets = Counter()
    for w in forms:
        kind = "letters" if w.isalpha() else ("digits" if any(c.isdigit() for c in w) else "marks")
        for f in [1, -1]:
            t = w[::f]
            if t[5] == t[13]:
                buckets[f, kind, t[:2]] += 1

    def matches(i, j, word):
        row = []
        for f in (1, -1):
            a = word[i] + word[j]
            v = [buckets[f, k, a] for k in ["letters", "marks", "digits"]]
            row.extend([sum(v), v[0]])
        return row

    def counts(i, j, w):
        a, b, c, d = matches(i, j, w)
        e, g, h, k = matches(i, j, w[::-1])
        return [a, e, c, h, b, g, d, k]

    for i, j in permutations(range(len(suffix)), 2):
        yield ("layout", i + 1, j + 1, *counts(i, j, suffix))
    for f in (1, -1):
        for i in range(len(suffix)):
            t = suffix[::f]
            u = t[i:] + t[:i]
            a, b, c, d = matches(8, 14, u)
            yield ("suffix", f, i, u, a, c, b, d)


def collect(root, out):
    out.mkdir(parents=True, exist_ok=True)
    _, x, y = next(variants(root / "raw"))
    forms = defaultdict(list)
    for s in sources():
        forms[s.text].append(s)
    counts, rows = table(x, y, forms)
    write(
        out / "counts.tsv",
        "direction style abbreviated changes histories",
        [(*p, v) for p, v in sorted(counts.items())],
    )
    write(
        out / "cases.tsv",
        "direction style abbreviated source link edit reading mask letters yFailed bothFailed printedFailed",
        rows,
    )
    results = defaultdict(list)
    for test, *record in trials(forms):
        results[test].append(record)
    write(out / "controls.tsv", "i j ff fr rf rr letterFF letterFR letterRF letterRR", results["layout"])
    write(out / "turns.tsv", "step start suffix forward reverse letterForward letterReverse", results["suffix"])


if __name__ == "__main__":
    collect(*map(Path, sys.argv[1:]))
