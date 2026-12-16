import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path
from string import ascii_uppercase

from catalog import variants, write
from copied import conflicts, letters
from row import repairs, sources, suffix
from whole import problems

ending = ("ALONG", "THE", "RADIANS")
wildcard = "RADIANS AND ? INCHES"
historic = (True, False, True, True, False, True, True, True, False)


def indexes(words, flags):
    start = 0
    order = []
    for w, b in zip(words, flags, strict=True):
        r = range(start, start + len(w))
        order.extend(reversed(r) if b else r)
        start += len(w)
    return tuple(order)


def select(text, order):
    return "".join(text[i] for i in order)


def observed(data):
    route = [int(i) - 307 for i in (data / "solutions/z340-route.tsv").read_text().split() if int(i) >= 307]
    words = ["LIFE", "WILL", "BE", "AN", "EASY", "ONE", "IN", "PARADICE", "DEATH"]
    if tuple(route) != indexes(words, historic):
        raise ValueError("Unexpected last section")
    signs = "".join((data / "raw/z340.txt").read_text().split())[-34:]
    table = dict(l.split() for l in (data / "solutions/z340-key.tsv").read_text().splitlines())
    if "".join(table[signs[i]] for i in route) != "".join(words):
        raise ValueError("Last section mismatch")
    return route


def omit(order, holes):
    remap = {i: k for k, i in enumerate(j for j in range(len(order)) if j not in holes)}
    return tuple(remap[i] for i in order if i in remap)


def orientations(words):
    for flags in product(*((False, True) if len(w) > 1 else (False,) for w in words)):
        yield indexes(words, flags)


@dataclass(frozen=True)
class Source:
    text: str
    kind: str
    words: tuple

    @property
    def phrase(self):
        return " ".join(self.words)

    @property
    def reading(self):
        return self.text + suffix


def alternatives():
    for s in sources():
        yield Source(s.text, s.style, tuple(s.phrase.split()))
    yield Source(wildcard.replace(" ", ""), "postscript", tuple(wildcard.split()))


def value(text, pairs):
    if "?" not in text:
        return text
    chars = list(text)
    for a, b in pairs:
        if chars[a] == "?":
            chars[a] = chars[b]
        if chars[b] == "?":
            chars[b] = chars[a]
    return "".join(chars).replace("?", "~")


def relation(signs):
    return tuple(sorted(tuple(sorted((signs.index(a), signs.rindex(a)))) for a in "C9O"))


def possible(text, pairs):
    v = value(text, pairs)
    n = len(problems(v, pairs))
    return n, repairs(v, pairs)


def shape(x, k):
    mask = "".join(k.get(c, "?") for c in x)
    return mask if all(c in ascii_uppercase + "?" for c in mask) else "-"


class Report:
    def __init__(self, x, y, template):
        self.x = x
        self.short = select(x, [i for i in template if i < len(x)])
        self.y = y
        self.counts = Counter()
        self.fits = defaultdict(set)
        self.witnesses = set()
        self.projections = Counter()

    def record(self, label, s, routed, n, changed):
        group = label, s.kind
        self.counts[*group, n] += 1
        if n > 1:
            return
        for literal, site in changed:
            k = letters(routed, literal)
            if k is None:
                raise ValueError("Unrepaired pair")
            fixed = shape(self.x, k)
            other = shape(self.short, k)
            yfail = conflicts("", routed, k)
            both = conflicts(self.x, routed, k)
            printed = conflicts("", self.y, k)
            ink = conflicts(self.x, self.y, k)
            q = label, n
            sign_key = "".join(k[c] for c in self.y)
            hist = self.fits[q]
            hist.add((s.text, site, literal, sign_key))
            if fixed != "-":
                self.projections[*q, fixed, other] += 1
            flags = (n == 0, not yfail, not printed, not both, not ink)
            self.counts[*group, n, "repairs"] += 1
            self.counts[*group, n, "letters"] += fixed != "-"
            self.counts[*group, n, "reading"] += not yfail
            self.counts[*group, n, "ink"] += not printed
            self.counts[*group, n, "joint"] += fixed != "-" and not both
            self.counts[*group, n, "jointInk"] += fixed != "-" and not ink
            if any(flags):
                self.witnesses.add(
                    (
                        *q,
                        s.phrase,
                        site,
                        literal,
                        sign_key,
                        routed,
                        fixed,
                        other,
                        yfail or "-",
                        printed or "-",
                        both or "-",
                        ink or "-",
                    )
                )

    def save(self, out):
        labels = sorted({q[:2] for q in self.counts})
        kinds = ["repairs", "letters", "reading", "ink", "joint", "jointInk"]
        write(
            out / "counts.tsv",
            "route kind conflicts histories " + " ".join(kinds),
            (
                (r, k, i, self.counts[r, k, i], *(self.counts[r, k, i, j] for j in kinds))
                for r, k in labels
                for i in range(4)
            ),
        )
        write(
            out / "unique.tsv",
            "route conflicts original reading key tuples",
            (
                (*p, len({v[0] for v in a}), len({v[2] for v in a}), len({v[-1] for v in a}), len(a))
                for p, a in sorted(self.fits.items())
            ),
        )
        write(
            out / "witnesses.tsv",
            "route conflicts opening change reading key order mask short yFailed inkFailed bothFailed jointInkFailed",
            sorted(self.witnesses),
        )
        write(
            out / "projections.tsv",
            "route conflicts mask short histories",
            ((*p, n) for p, n in sorted(self.projections.items())),
        )


def project(forms, order, report, out):
    groups = defaultdict(list)
    for holes in combinations(range(34), 2):
        r = omit(order, holes)
        groups[select(report.y, r)].append(holes)
    cache = {}
    rows = []
    for v, sets in sorted(groups.items()):
        p = relation(v)
        if p not in cache:
            cache[p] = Counter()
            for s in forms:
                n, _ = possible(s.reading, p)
                cache[p][n] += 1
        roles = [
            role
            for role, g in zip(("left", "center", "right"), ((32, 33), (17, 33), (17, 18)), strict=True)
            if g in sets
        ]
        traits = " ".join(f"{a + 1},{b + 1}" for a, b in p)
        rows.append((v, traits, len(sets), ",".join(roles) or "-", *(cache[p][i] for i in range(4))))
        for s in forms:
            n, c = possible(s.reading, p)
            report.record("physical", s, v, n, c)
            for label in roles:
                report.record(label, s, v, n, possible(s.reading, p)[1])
    write(out / "physical.tsv", "signs pairs placements alignment exact one two three", rows)


def preset(forms, report):
    for s in forms:
        words = s.words + ending
        n = len(words)
        if n > len(historic):
            raise ValueError("Too many words")
        for name, flags in (("prefix", historic[:n]), ("suffix", historic[-n:])):
            v = select(report.y, indexes(words, flags))
            report.record(name, s, v, *possible(s.reading, relation(v)))


def flexible(forms, report):
    y = report.y
    lower = defaultdict(list)
    for step in (1, -1):
        for order in orientations(ending):
            row = select(y[17:][::step], order)
            lower[step, suffix[row.index("C")], suffix[row.index("9")]].append(row)
    for s in forms:
        text = s.reading
        for heading in (1, -1):
            for order in orientations(s.words):
                top = select(y[:17][::heading], order)
                a, b, c, d = top.index("C"), top.index("9"), top.index("O"), top.rindex("O")
                for (step, i, j), tails in lower.items():
                    n = (text[a] != i) + (text[b] != j) + (text[c] != text[d])
                    if "?" in text:
                        n = len(problems(value(text, relation(top + tails[0])), relation(top + tails[0])))
                    label = ("f" if heading == 1 else "r") + ("f" if step == 1 else "r")
                    if n > 1:
                        report.counts[label, s.kind, n] += len(tails)
                    else:
                        for tail in tails:
                            u = top + tail
                            report.record(label, s, u, *possible(text, relation(u)))


def collect(data, out, mode):
    out.mkdir(parents=True, exist_ok=True)
    _, x, y = next(variants(data / "raw"))
    order = observed(data)
    report = Report(x, y, order)
    forms = list(alternatives())
    if mode == "physical":
        project(forms, order, report, out)
    elif mode == "preset":
        preset(forms, report)
    elif mode == "free":
        flexible(forms, report)
    else:
        raise ValueError("Unknown route family")
    report.save(out)


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
