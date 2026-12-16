import argparse
from pathlib import Path

from .audit import Model, legal, table, vocabularies
from .orders import check_score, printed_text, records
from .support import SHORT, layouts

SWAPPED = SHORT.translate(str.maketrans("zK", "Kz"))
COUNTS = {"cycles": 198057600, "both": 34604384, "placements": 20356174}


def check(row, marks, model):
    reason = row["domain"]
    if int(row["readings"]) != COUNTS[reason]:
        raise ValueError(row)
    source = row["signs"]
    other = SHORT if source == SWAPPED else SWAPPED
    text = row["reading"]
    here = printed_text(source, text)
    there = printed_text(other, text)
    required = "common" if reason == "cycles" else "union"
    if not legal(here, (required, 0, 0), marks):
        raise ValueError(("Failed original", here, reason))
    shared = legal(there, ("common", 0, 0), marks)
    units = legal(there, ("union", 0, 0), marks)
    if shared != (reason == "placements") or units:
        raise ValueError(("Incorrect elimination", there, reason))
    check_score(row, model)


def report(root, name, marks=None, model=None):
    data = records(root/"swap"/f"{name}.tsv")
    base = {(r["domain"], r["boundary"], r["model"]): int(r["total"])
            for r in table(root/"short"/f"{name}.tsv") if r["domain"] in {"common", "union"}}
    if model:
        for r in data.values():
            check(r, marks, model)
    if len(data) != 24:
        raise ValueError(len(data))
    for (domain, boundary, channel), total in base.items():
        reasons = ["cycles"] if domain == "common" else ["both", "placements"]
        def mass(signs, reason):
            return int(data[signs, reason, boundary, channel]["total"])
        lost = sum(mass(SHORT, r) for r in reasons)
        added = sum(mass(SWAPPED, r) for r in reasons)
        share = mass(SHORT, reasons[0])/lost
        if not 0 < lost < total:
            raise ValueError("The eliminated weight should be a proper fraction of the original")
        print(name, domain, boundary, channel, f"{lost/total:.8%}", f"{share:.8%}",
              f"{added/total:.8%}", f"{(total-lost+added)/total:.10f}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("results", type=Path)
    parser.add_argument("--inputs", type=Path)
    parser.add_argument("--terms", type=Path)
    args = parser.parse_args()
    print("vocabulary population boundary channel removed cycle_fraction added ratio")
    if args.inputs:
        marks = dict(layouts())
        for name, words in vocabularies(args.inputs, args.terms):
            report(args.results, name, marks, Model(words))
    else:
        for name in ("book", "contemporary", "writer"):
            report(args.results, name)


if __name__ == "__main__":
    main()
