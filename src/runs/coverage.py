import math
import sys
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path

from catalog import write
from complete import Frame
from families import pin
from projected import labels, letters, load, match, placements, sequence
from ranking import models, read, verify

scenarios = tuple(product((0, 1), (5, 6)))


def select(name):
    return 1 << labels.index(name)


def unions():
    for i, name in enumerate(labels):
        yield name, 1 << i
    yield "oneSubstitution", select("INCHES.substitution") | select("RADIANS.substitution")
    yield "oneSwap", select("INCHES.swap") | select("RADIANS.swap")
    yield "oneDeletion", select("INCHES.deletion") | select("RADIANS.deletion")
    yield "oneInsertion", select("INCHES.insertion") | select("RADIANS.insertion")
    yield "three", select("RADIANS.3.D") | select("INCHES.3.C") | select("INCHES.4.H")
    yield "literalOrSubstitution", 1 | select("INCHES.substitution") | select("RADIANS.substitution")
    yield "unitUnion", (1 << 9) - 1
    yield "blockUnion", sum(1 << i for i, v in enumerate(labels) if v.startswith("blocks"))
    yield "all", -1


def names(pattern):
    return ",".join(s for i, s in enumerate(labels) if pattern & (1 << i)) or "-"


@cache
def decoder(path, p, n):
    masks = {
        sum(letters(r[s]) << (26 * i) for i, s in enumerate(sequence)): int(r["flags"])
        for r in read(path / f"domains-{p}-{n}.tsv")
    }
    table = load(path / f"states-{p}-{n}.tsv")
    return masks, table


def identify(build, p, n, x):
    short = dict(zip("AENz0K0M0[NAM", x, strict=True))
    if "".join(short[c] for c in "AENz0K0M0[NAM") != x:
        raise ArithmeticError("Malformed short reading")
    v = "".join(short[s] for s in sequence)
    masks, table = decoder(build, p, n)
    t = table.apply(v)
    if match(masks, v) != t:
        raise ArithmeticError("Domain mismatch")
    blocked = int("C" in x) + 2 * ("H" in x) + 4 * ("D" in x[:5:2] or n == 6 and x[5] == "D")
    return t, blocked


def reference(dest, model):
    for kind in ("window", "projection"):
        for r in read(dest / f"{kind}-{model}.tsv"):
            if r["event"] == "text" and int(r["rank"]) == 1:
                yield (r["class"], int(r["length"])), (int(r["readings"]), float(r["mass"]), r["text"])


def summarize(rows, ref, p, n):
    for name, mask in unions():
        subset = [r for r in rows if mask == -1 or int(r["events"]) & mask]
        amount = sum(int(r["readings"]) for r in subset)
        weight = math.fsum(float(r["mass"]) for r in subset)
        best = max(subset, key=lambda r: float(r["weight"]), default=None)
        first = best["first"] if best else "-"
        tag = {
            "literal": "both-padded" if p else "both",
            "all": "padded" if p else "fixed",
            "RADIANS.3.D": "distance-padded" if p else "distance",
        }.get(name)
        if tag:
            expected, likelihood, leader = ref[tag, n]
            if amount != expected or not math.isclose(likelihood, weight, rel_tol=1e-9) or first != leader:
                raise ArithmeticError((name, amount, expected, weight, likelihood, first, leader))
        beyond = [r for r in subset if not (int(r["events"]) & 1)]
        extra = sum(int(r["readings"]) for r in beyond)
        mass = math.fsum(float(r["mass"]) for r in beyond)
        winner = max(beyond, key=lambda r: float(r["weight"]), default=None)
        yield name, amount, weight, first, extra, mass, winner["first"] if winner else "-"


def results(build, dest):
    baseline = {}
    for model in models:
        records = list(read(build / f"{model}.tsv"))
        ref = dict(reference(dest, model))
        for p, n in scenarios:
            group = [r for r in records if (int(r["pad"]), int(r["width"])) == (p, n)]
            for r in group:
                t, conflict = identify(build, p, n, r["first"])
                if (t, conflict) != (int(r["events"]), int(r["conflicts"])):
                    raise ArithmeticError("Inconsistent partition")
                triple = select("RADIANS.3.D") | select("INCHES.3.C") | select("INCHES.4.H")
                if bool(t & triple) != bool(t & 35) or bool(t & 1) != (conflict == 0):
                    raise ArithmeticError("Cross-check failed")
                key = (p, n, t, conflict)
                count = int(r["readings"])
                if baseline.setdefault(key, count) != count:
                    raise ArithmeticError("Different sizes for same set")
            for values in summarize(group, ref, p, n):
                yield model, p, n, *values


def passages(build, source):
    matches = Counter()
    for r in read(source / "intervals.tsv"):
        if r["profile"] != "fixed":
            continue
        n = {"five": 5, "six": 6}[r["overlap"]]
        x = r["reading"]
        t, d = identify(build, 0, n, x)
        matches[(r["group"], n, int(r["edits"]), x, d, names(t))] += 1
    for k, m in sorted(matches.items()):
        yield *k, m


def examples(data, unit, build, dest):
    for p, n in scenarios:
        frame = Frame.load(data, p, n)
        tested = {}
        for r in read(dest / "coverage.tsv"):
            if (int(r["pad"]), int(r["width"])) != (p, n):
                continue
            for x in (r["first"], r["new_first"]):
                if x != "-":
                    tested[x] = identify(build, p, n, x)[0]
        if not p:
            for r in read(dest / "passages.tsv"):
                if int(r["width"]) == n:
                    x = r["reading"]
                    tested[x] = identify(build, p, n, x)[0]
        requests = {x: dict(zip(frame.layout.x, x, strict=True)) for x in tested}
        for events, row in placements(unit, p, n):
            tags = sum(select(e) for e in events)
            fixed = pin(frame, row)
            for x, wanted in tested.items():
                if not (tags & wanted):
                    continue
                key = requests[x]
                if any(key.get(s, c) != c for s, c in fixed.items()):
                    continue
                first = next(frame.branches(fixed | key), None)
                if not first:
                    continue
                found, y = frame.read(first)
                if x != found or not verify(frame, x, y):
                    raise ArithmeticError("Completion rejected")
                for word in ("angle", "distance"):
                    start = int(row[word + "_start"]) - 1
                    if not y.startswith(row[word + "_number"] + row[word], start):
                        raise ArithmeticError("Text mismatch")
                yield p, n, x, names(tags & wanted), row["angle_start"], row["distance_start"], y
                tested[x] &= ~tags
        if any(tested.values()):
            raise ArithmeticError({x: names(t) for x, t in tested.items() if t})


if __name__ == "__main__":
    data, build, results_dir = map(Path, sys.argv[1:])
    source = results_dir / "runs"
    dest = source / "projected"
    dest.mkdir(exist_ok=True, parents=True)
    write(
        dest / "coverage.tsv",
        "model pad width class readings mass first new_readings new_mass new_first",
        results(build, results_dir / "emission"),
    )
    write(dest / "passages.tsv", "group width edits reading conflicts events occurrences", passages(build, source))
    write(
        dest / "examples.tsv",
        "pad width reading events first second completion",
        examples(data, source / "units", build, dest),
    )
    write(
        dest / "partitions.tsv",
        "model pad width events conflicts readings mass first weight",
        (tuple(r.values()) for m in models for r in read(build / f"{m}.tsv")),
    )
    write(dest / "labels.tsv", "index event", enumerate(labels))
