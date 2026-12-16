from collections import defaultdict
import math
from pathlib import Path
import statistics
import sys

from report import read, write


def ratio(num, den):
    p = sum(num) / sum(den)
    deviations = [n - p * d for n, d in zip(num, den, strict=True)]
    se = statistics.stdev(deviations) * math.sqrt(len(num)) / sum(den)
    return p, se


def subsets(directory):
    yield ("reference", "capacity", "error", "labels", "mask", "groups", "factor", "se", "sampled", "sampled_se",
           "difference", "difference_se", "max_share")
    for corpus in ("brown3", "books3"):
        records = defaultdict(list)
        for row in read(directory / f"links-{corpus}.tsv"):
            records[row["capacity"], row["error"], row["labels"], row["mask"]].append(row)
        for key, rows in records.items():
            weights = [float(r["weight"]) for r in rows]
            values = [float(r["integrated"] or r["sampled"]) * w for r, w in zip(rows, weights, strict=True)]
            sampled = [float(r["sampled"]) * w for r, w in zip(rows, weights, strict=True)]
            delta = [s - v for s, v in zip(sampled, values, strict=True)]
            yield (corpus, *key, len(rows), *ratio(values, weights), *ratio(sampled, weights),
                   *ratio(delta, weights), max(values) / sum(values))


def combined(directory, names):
    yield ("reference", "capacity", "schedule", "route", "groups", "positive", "positive_se", "exact", "exact_se",
           "exclusion", "exclusion_se", "log_joint", "log_relative_se", "direct", "direct_se", "independent_z",
           "max_share", "min_leave_out", "max_leave_out", "median_hits")
    direct = {(r["corpus"], r["capacity"], r["schedule"], r["reading"]): r for r in read(directory / "summary.tsv")}
    for name in names:
        groups = defaultdict(list)
        for row in read(directory / f"merge-{name}.tsv"):
            groups[name, row["capacity"], row["schedule"], row["reading"]].append(row)
        for key, rows in groups.items():
            m = {"z408": 57, "z340": 68}[key[1]]
            full = [float(r["exact"]) for r in rows]
            anchors = [float(r["positive"]) for r in rows]
            weights = [float(r["x"]) * float(r["y"]) for r in rows]
            mu, se = ratio(full, weights)
            v, e = float(direct[key]["factor"]), float(direct[key]["factor_se"])
            leave_one = [(sum(full) - num) / (sum(weights) - den) for num, den in zip(full, weights, strict=True)]
            likelihood = math.log(statistics.mean(full) * math.perm(m - 29, 3) / math.perm(m, 8))
            err = statistics.stdev(full) / math.sqrt(len(full)) / statistics.mean(full)
            yield (*key, len(rows), *ratio(anchors, weights), mu, se, *ratio(full, anchors), likelihood, err, v, e,
                   (mu - v) / math.hypot(se, e), max(full) / sum(full), min(leave_one), max(leave_one),
                   statistics.median(int(r["hits"]) for r in rows))


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    write(folder / "subsets.tsv", subsets(folder))
    if len(sys.argv) > 2:
        write(folder / "merged.tsv", combined(folder, sys.argv[2:]))
