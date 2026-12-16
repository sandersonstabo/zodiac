from argparse import ArgumentParser
from collections import defaultdict
from math import fsum, log
from pathlib import Path
from shutil import copyfile

from .analysis import read, costs, assess, save


def metrics(rows):
    size = len(rows)
    return [sum(int(r["high"]) <= n for r in rows) / size for n in (1, 5, 20)] + [
        -fsum(log(float(r["probability"])) for r in rows) / size]


def controls(group, lookup):
    yield "occurrence", len(group), *metrics(group)
    for label in ("book", "text"):
        units = defaultdict(list)
        for row in group:
            document = row["source"]
            key = document if label == "book" else lookup[document, row["offset"]]
            units[key].append(row)
        yield label, len(units), *(fsum(v) / len(units) for v in zip(*(metrics(r) for r in units.values())))


def compare(root, directory, turns):
    directory.mkdir(parents=True, exist_ok=True)
    cost = costs(turns)
    lookup = {}
    with (root / "frames.tsv").open() as frames:
        for row in frames:
            source, offset, _, text = row.split()
            lookup[source, offset] = text
    target, tests = defaultdict(list), defaultdict(list)
    for r in read(root / "sequence.tsv"):
        key = r["language"], r["boundary"], r["model"]
        if r["source"] == "z13":
            target[key].append(r)
        else:
            tests[key].append(r)
    header = ["language", "context", "model"]
    save(directory / "controls.tsv", [*header, "weight", "units", "top1", "top5", "top20", "loss"],
         ((*k, *result) for k, group in sorted(tests.items()) for result in controls(group, lookup)))
    save(directory / "comparison.tsv", [*header, "mass3", "mass4", "best3", "best4", "best", "top", "ir", "rank"],
         ((*k, *assess(group, cost)) for k, group in sorted(target.items())))
    save(directory / "fills.tsv", [*header, "fill", "skips", "probability", "low", "high"],
         ((*k, r["fill"], cost[r["fill"]], r["probability"], r["low"], r["high"])
          for k, group in sorted(target.items()) for r in group))
    for name in ("parts.tsv", "blocks.tsv"):
        copyfile(root / name, directory / name)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--turns", type=Path, default=Path("research/results/turns/cost.tsv"))
    args = parser.parse_args()
    compare(args.root, args.directory, args.turns)
