import csv
from argparse import ArgumentParser
from pathlib import Path

from src.infill.context import solution


def messages():
    return {key: solution(key).decode() for key in ("z408", "z340")}


def candidates(directory):
    for name, width in (("published", 13), ("direct", 32)):
        with (directory / (name + ".tsv")).open() as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                if len(row["text"]) == width:
                    yield row["id"], row["text"]


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    options = parser.parse_args()
    for label, text in (*messages().items(), *candidates(options.directory)):
        print(label, text, sep="\t")
