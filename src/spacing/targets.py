from argparse import ArgumentParser
import csv
import sys

from src.infill.constraints import placements
from src.infill.witness import construct


def requests():
    for i, case in enumerate(placements(), 1):
        print("units", i, i, case.visible, "-", sep="\t")


def annotate(rows):
    cases = list(placements())
    used = set()
    reader = csv.DictReader(rows, delimiter="\t")
    fields = ["radians", "inches", "key", "inventory", *reader.fieldnames]
    writer = csv.DictWriter(sys.stdout, fieldnames=fields, delimiter="\t", lineterminator="\n")
    writer.writeheader()
    for row in reader:
        index = int(row["index"])
        if index not in range(1, len(cases)+1):
            raise ValueError("Missing placement")
        case = cases[index-1]
        if row["mask"] != case.visible or row["source"] != "units":
            raise ValueError("Wrong placement")
        trial = construct(case, row["reading"])
        writer.writerow(dict(row, radians=case.radians, inches=case.inches, key=int(trial is not None),
                             inventory=int(trial is not None and trial.local())))
        used.add((index, row["model"]))
    if used != {(i+1, m) for i in range(len(cases)) for m in ("literal", "spelling")}:
        raise ValueError("Incomplete placements")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--results", action="store_true")
    if parser.parse_args().results:
        annotate(sys.stdin)
    else:
        requests()
