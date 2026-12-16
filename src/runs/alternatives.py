import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product
from pathlib import Path

from assignments import check_assignment
from blocks import disjoint, starts, words
from catalog import write
from complete import Branch, Frame, draws
from families import fill
from fragments import columns, compact, projected, union_count
from ranking import verify

from units import angle, distance


@dataclass(frozen=True, order=True)
class Phrases:
    i: int
    number: str
    j: int
    measure: str

    def pins(self, frame):
        return frame.pin((*enumerate(self.number + angle, self.i), *enumerate(self.measure + distance, self.j)))

    def fields(self):
        return self.i + 1, self.number, self.j + 1, self.measure

    def fits(self, y):
        return y.startswith(self.number + angle, self.i) and y.startswith(self.measure + distance, self.j)

    def word_breaks(self):
        left = self.i + len(self.number)
        right = self.j + len(self.measure)
        return {0, self.i, left, left + len(angle), self.j, right, right + len(distance), 32}


def models(data, pad, width):
    g = Frame.load(data, pad, width)
    return {
        label: Frame(g.layout, p, p)
        for label, p in zip(("early", "late", "minimum"), [*g.profiles, g.common], strict=True)
    } | {"both": g}


def candidates(frame, names):
    a = list(starts(frame, names, angle, False))
    b = list(starts(frame, names, distance, False))
    for (i, u), (j, v) in product(a, b):
        if disjoint(i, u.length, j, v.length):
            pair = Phrases(i, u.name, j, v.name)
            if pair.pins(frame) is not None:
                yield pair


def placements(frame, names):
    forms = {}
    for pair in candidates(frame, names):
        count, example = frame.summary(pair.pins(frame))
        if count:
            x, y = frame.read(example)
            if not pair.fits(y):
                raise ArithmeticError("Lost required blocks")
            forms[pair] = count, x, y
    return forms


def materialize(frame, key):
    completed = {symbol: key[label] for symbol, label in frame.names.items()}
    return check_assignment(frame.layout, completed, *frame.profiles)


def families(frame, pins):
    for branch in frame.branches(pins):
        for fixed in fill(branch):
            yield fixed, branch.stock


def identifiers(frame, records):
    for fixed, stock in records:
        tag = "".join(fixed.get(s, "-") for s in frame.blocks)
        yield tag, fixed, stock


def matches(first, second, known):
    free = [(i, s) for i, s in enumerate(first.blocks) if s in first.outer and s not in known]
    buckets = defaultdict(list)
    for tag, fixed, stock in identifiers(first, families(first, known)):
        for i, s in free:
            buckets[s, tag[:i] + tag[i + 1 :]].append((fixed, stock))
    for tag, right, b in identifiers(second, families(second, known)):
        for i, s in free:
            for left, a in buckets.get((s, tag[:i] + tag[i + 1 :]), ()):
                yield s, left, a, right, b


def choices(s, fixed, stock):
    if s in fixed:
        yield fixed[s], stock
    else:
        for c, v in stock.items():
            if v:
                yield c, stock - Counter({c: 1})


def neighbors(first, second, pair):
    known = pair.pins(first)
    if not known or known != pair.pins(second):
        return
    for s, left, a, right, b in matches(first, second, known):
        for (c, p), (d, q) in product(choices(s, left, a), choices(s, right, b)):
            if c == d:
                continue
            stock = p & q
            used = {left[t] for t in first.local if t in left}
            short = {t: first.cost[t] for t in first.local if t not in left}
            missing = tuple(t for t in first.outer if t not in left and t != s)
            count = draws(stock, used, list(short.values()), len(missing))
            if count:
                branch = Branch(count, left | {s: c}, first.tiers, short, (), stock, used, missing)
                key = branch.realize()
                x, y = materialize(first, key)
                u, v = materialize(second, key | {s: d})
                site = first.layout.y.index(s)
                if x != u or not pair.fits(y) or not pair.fits(v) or v != y[:site] + d + y[site + 1 :]:
                    raise ArithmeticError("Invalid joint completion")
                yield (site + 1, c, d), x, y, v, branch


def common_shorts(first, second, pair):
    left, right = [compact(set(projected(f, pair.pins(f)))) for f in (first, second)]
    return compact({a & b for a in left for b in right if all(columns(a & b))})


def forties(first, second, p):
    texts = [head + "FORTYINCHES" + p.number + "RADIANSEG" for head in ("DGAOOYEBD", "DGDOOYYBD")]
    x = "DIANSESFSBADF"
    for f, y in zip((first, second), texts, strict=True):
        if not p.fits(y) or not verify(f, x, y):
            raise ValueError("Missing two-letter witness")
    return x, *texts


def compare(data, output, pad, width):
    profiles = models(data, pad, width)
    names = words(Path("src/Zodiac/Numbers/Statements.lean"))
    results = {k: placements(f, names) for k, f in profiles.items()}
    for model, rows in results.items():
        print(pad, width, model, len(rows), sum(x[0] for x in rows.values()), flush=True)
    if results["both"]:
        raise ArithmeticError("Violates number exclusion")
    target = output / f"placements-{pad}-{width}.tsv"
    write(
        target,
        "inventory angle_start angle_name distance_start distance_name readings x y",
        ((label, *p.fields(), *v) for label, t in results.items() for p, v in sorted(t.items())),
    )
    common = sorted(results["early"].keys() & results["late"].keys())
    closest = {}

    def joint():
        for pair in common:
            totals = Counter()
            examples = {}
            for cell, x, y, z, branch in neighbors(profiles["early"], profiles["late"], pair):
                totals[cell] += branch.count
                examples.setdefault(cell, (x, y, z))
            for cell, n in sorted(totals.items()):
                closest.setdefault(pair, examples[cell])
                yield *pair.fields(), *cell, n, *examples[cell]

    write(
        output / f"adjacent-{pad}-{width}.tsv",
        "angle_start angle_name distance_start distance_name site from to triples x early late",
        joint(),
    )
    all_sets = []

    def intersection():
        for pair in common:
            a, b = profiles["early"], profiles["late"]
            boxes = common_shorts(a, b, pair)
            all_sets.extend(boxes)
            witness = closest[pair] if pair in closest else forties(a, b, pair)
            x, y, z = witness
            if not pair.fits(y) or not pair.fits(z) or not verify(a, x, y) or not verify(b, x, z):
                raise ArithmeticError("Invalid common reading")
            distance = sum(p != q for p, q in zip(y, z, strict=True))
            if distance != (1 if pair in closest else 2):
                raise ArithmeticError("Wrong minimum distance")
            yield *pair.fields(), union_count(boxes), distance, *witness

    write(
        output / f"shared-{pad}-{width}.tsv",
        "angle_start angle_name distance_start distance_name shorts gap x early late",
        intersection(),
    )
    return pad, width, len(common), len(closest), union_count(all_sets)


if __name__ == "__main__":
    output = Path(sys.argv[2])
    output.mkdir(exist_ok=True, parents=True)
    write(
        output / "intersections.tsv",
        "pad width placements adjacent distinct_x",
        (compare(Path(sys.argv[1]), output, pad, width) for pad, width in product((0, 1), (5, 6))),
    )
