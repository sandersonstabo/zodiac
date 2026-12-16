import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from complete import Frame
from ranking import read, verify

from units import changes


def compatible(value, covered, edits, restricted):
    if edits == 2:
        return covered == "-"
    if restricted and sum(len(w) <= 2 for w in covered.split()) > 1:
        return False
    clean = covered.replace(" ", "")
    return (
        value == clean
        if edits == 0
        else edits == 1 and any(candidate == clean for _, _, candidate in changes(value))
    )


def fixed_key(frame, x):
    free = {frame.names[c]: v for c, v in zip(frame.layout.x, x, strict=True)}
    locked = frame.pin(enumerate("ONEINCHANDARADIAN", 8))
    if not locked or any(free[c] != locked[c] for c in free.keys() & locked.keys()):
        raise ValueError("Inconsistent phrase")
    return free | locked


def check(data, out):
    totals = Counter()
    letters = defaultdict(set)
    frames = {(pad, n): Frame.load(data, pad, n) for pad, n in product([0, 1], [5, 6])}
    candidates = {
        (line["x"], int(line["pad"]), int(line["width"]))
        for line in read(out / "ranked.tsv")
        if line["lexicon"] == "early" and line["restricted"] == "1"
    }
    for row in read(out / "outside.tsv"):
        x, y = row["x"], row["y"]
        pad, n = int(row["pad"]), int(row["width"])
        limit = int(row["restricted"])
        group = x, pad, n, row["lexicon"], limit
        if (
            y[8:25] != "ONEINCHANDARADIAN"
            or y[1] != y[31]
            or y[1] not in row["seconds"]
            or not verify(frames[pad, n], x, y)
        ):
            raise ArithmeticError("Outside witness does not satisfy the key model")
        for span, edge, field in [(y[:8], "start", "left"), (y[25:], "end", "right")]:
            if not compatible(span, row[edge], int(row[field]), limit):
                raise ArithmeticError("Outside section has the wrong words")
        totals[group] += int(row["count"])
        letters[group].update(row["seconds"])
    expected = {}
    for x, pad, n in sorted(candidates):
        f = frames[pad, n]
        known = fixed_key(f, x)
        count, _ = f.summary(known)
        options = {branch.fixed["9"] for branch in f.branches(known)}
        for lex, limit in product(["early", "english", "union"], range(2)):
            group = x, pad, n, lex, limit
            expected[group] = count
            if letters[group] != options:
                raise ArithmeticError("Possible endpoints differ")
    if expected != totals:
        raise ArithmeticError("Incorrect counts")
    return sum(totals.values()) // 6


if __name__ == "__main__":
    print(check(*map(Path, sys.argv[1:])))
