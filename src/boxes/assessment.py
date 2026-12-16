import csv
import sys
from fractions import Fraction
from pathlib import Path

from src.infill.constraints import placements
from src.infill.witness import construct

DIMENSIONS = ("radians", "inches", "boundary", "model", "mode")
NUMBERS = ("rows", "strings", "path", "chosen", "total")


def read(stream):
    values = {}
    for row in csv.DictReader(stream, delimiter="\t"):
        key = tuple(row[x] for x in DIMENSIONS)
        if key in values:
            raise ValueError("Duplicate category")
        for field in NUMBERS:
            row[field] = int(row[field])
        if not row["total"] >= row["chosen"] >= row["path"] > 0:
            raise ValueError("Probability outside bounds")
        values[key] = row
    return values


def verify(case, row, expected):
    mode, text = row["mode"], row["reading"]
    if mode in {"supplied", "youand"}:
        case = case.constrain("."*5+"YOUAND"+"."*21)
        if case is None or text[5:11] != "YOUAND":
            raise ValueError("Missing additional wording")
    if mode in {"supplied", "open"}:
        if row["strings"] != 26**case.visible.count("."):
            raise ValueError("Invalid unconstrained space")
        if mode == "open" and row["boundary"] == "clipped":
            earlier = expected[row["radians"], row["inches"], row["model"]]
            if any(int(earlier[k]) != row[k] for k in ("path", "total")):
                raise ValueError("Visible mass changed")
            if text == earlier["reading"] and int(earlier["chosen"]) != row["chosen"]:
                raise ValueError("Point probability changed")
        return "-", "-"
    if mode not in {"key", "inventory", "youand"}:
        raise ValueError("Unexpected model")
    if row["strings"] != case.sizes()[1 if mode == "key" else 2]:
        raise ValueError("Inconsistent number of strings")
    witness = construct(case, text)
    if not witness or (mode != "key" and not witness.local()):
        raise ValueError("No sign assignment for a proposed reading")
    return witness.short, witness.long


def assess(values, earlier):
    cases = {(str(c.radians), str(c.inches)): c for c in placements()}
    expected = {(r["radians"], r["inches"], r["model"]): r for r in earlier}
    for key, row in values.items():
        signs = verify(cases[key[:2]], row, expected)
        if row["mode"] == "open":
            continue
        reference = "supplied" if row["mode"] == "youand" else "open"
        base = values[(*key[:-1], reference)]
        proportion = Fraction(row["strings"], base["strings"])
        conditional = Fraction(row["total"], base["total"])
        share = Fraction(row["chosen"], row["total"])
        if not 0 < proportion <= 1 or not 0 < conditional <= 1:
            raise ValueError("Invalid conditional event")
        ratios = (proportion, conditional, conditional / proportion, share)
        yield (*key, reference, *(format(float(f), ".12g") for f in ratios), row["reading"], *signs)


def main():
    with Path(sys.argv[1]).open() as previous:
        data = assess(read(sys.stdin), csv.DictReader(previous, delimiter="\t"))
        print(*DIMENSIONS, "base", "uniform", "conditional", "gain", "share", "reading", "short", "long", sep="\t")
        for row in data:
            print(*row, sep="\t")


if __name__ == "__main__":
    main()
