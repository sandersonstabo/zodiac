from argparse import ArgumentParser
from collections import defaultdict
import csv
from math import fsum, log
from pathlib import Path
from statistics import median


def read(path):
    with path.open() as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def regions(path):
    affected = defaultdict(set)
    for row in path.read_text().splitlines():
        source, position, literal, _ = row.split()
        start = int(position)
        stop = start + len(literal.replace("-", ""))
        affected[source].update(range(max(1, start - 12), stop))
    return affected


def costs(path):
    result = {}
    for row in read(path):
        pair = row["fill"]
        result[pair] = min(result.get(pair, 100), int(row["skips"]))
    return result


def summarize(rows):
    size = len(rows)
    ranks = [(int(r["low"]) + int(r["high"])) / 2 for r in rows]
    loss = -fsum(log(float(r["probability"])) for r in rows) / size
    hits = tuple(sum(int(r["high"]) <= n for r in rows) for n in (1, 5, 20))
    return size, *hits, median(ranks), loss


def assess(group, cost):
    lookup = {r["fill"]: float(r["probability"]) for r in group}
    if len(group) != len(lookup) or cost.keys() != lookup.keys() or abs(fsum(lookup.values()) - 1) > 1e-12:
        raise ValueError("Incomplete conditional distribution")
    mass = [fsum(p for pair, p in lookup.items() if cost[pair] <= k) for k in (3, 4)]
    best = [max((pair for pair in lookup if cost[pair] <= k), key=lookup.get) for k in (3, 4, 100)]
    return (*mass, *best, lookup[best[-1]], lookup["IR"], 1 + sum(p > lookup["IR"] for p in lookup.values()))


def save(path, header, rows):
    with path.open("w") as out:
        print(*header, sep="\t", file=out)
        for row in rows:
            print(*(f"{x:.12g}" if isinstance(x, float) else x for x in row), sep="\t", file=out)


def analyze(path, directory, turns, edits):
    directory.mkdir(parents=True, exist_ok=True)
    affected = regions(edits)
    cost = costs(turns)
    target, tests = defaultdict(list), defaultdict(list)
    model = ["language", "boundary", "model"]
    for r in read(path):
        key = tuple(r[name] for name in model)
        source = r["source"]
        if source == "z13":
            target[key].append(r)
        elif source.startswith("book"):
            tests[("book", *key)].append(r)
        else:
            touched = int(r["offset"]) in affected[source]
            for name in (source, "solved", "edited" if touched else "other"):
                tests[(name, *key)].append(r)
    save(directory / "controls.tsv", ["source", *model, "size", "top1", "top5", "top20", "median", "loss"],
         ((*k, *summarize(group)) for k, group in sorted(tests.items())))
    save(directory / "comparison.tsv", [*model, "mass3", "mass4", "best3", "best4", "best", "top", "ir", "rank"],
         ((*k, *assess(group, cost)) for k, group in sorted(target.items())))
    save(directory / "fills.tsv", [*model, "fill", "skips", "probability", "low", "high"],
         ((*k, r["fill"], cost[r["fill"]], r["probability"], r["low"], r["high"])
          for k, group in sorted(target.items()) for r in group))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("rank", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--turns", type=Path, default=Path("research/results/turns/cost.tsv"))
    parser.add_argument("--edits", type=Path, default=Path("data/solutions/edits.tsv"))
    args = parser.parse_args()
    analyze(args.rank, args.directory, args.turns, args.edits)
