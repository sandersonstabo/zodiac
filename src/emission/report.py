import csv
import math
import statistics
import sys
from collections import defaultdict
from pathlib import Path


def read(path):
    with path.open() as file:
        yield from csv.DictReader(file, delimiter="\t")


def write(path, rows):
    with path.open("w") as file:
        writer = csv.writer(file, delimiter="\t", lineterminator="\n")
        for row in rows:
            writer.writerow([format(x, ".10g") if isinstance(x, float) else x for x in row])


def calibration(directory):
    yield ("sample", "source", "capacity", "schedule", "cases", "top", "mean_rank", "log_gain",
           "p50_se", "p90_se", "max_share", "dominant")
    for sample in ("control", "shuffle"):
        groups = defaultdict(lambda: defaultdict(dict))
        for r in read(directory / f"{sample}.tsv"):
            source = r["source"], r["capacity"], r["schedule"]
            pair = r["first"], r["second"], r["hidden"]
            groups[source][pair][r["reading"]] = tuple(float(r[f]) for f in ("log_mean", "relative_se", "max_share"))
        for model, pairs in sorted(groups.items()):
            ranks = []
            log_gain = []
            se = []
            shares = []
            for (_, _, hidden), trials in pairs.items():
                if len(trials) != 5:
                    raise ValueError("Missing readings")
                truth = trials[hidden][0]
                ranks.append(1 + sum(v[0] > truth for v in trials.values()))
                log_gain.append(-math.log(sum(math.exp(v[0] - truth) for v in trials.values()) / len(trials)))
                se.extend(v[1] for v in trials.values())
                shares.extend(v[2] for v in trials.values())
            yield (sample, *model, len(ranks), ranks.count(1), statistics.mean(ranks), statistics.mean(log_gain),
                   statistics.median(se), statistics.quantiles(se, n=10)[8], max(shares), sum(x > .5 for x in shares))


def uncertainty(values):
    return statistics.stdev(values) / len(values) ** .5


def discrepancy(a, b):
    scale = math.hypot(uncertainty(a), uncertainty(b))
    return (statistics.mean(a) - statistics.mean(b)) / scale if scale else 0


def summary(directory, names):
    yield ("corpus", "capacity", "schedule", "reading", "n", "log_x", "log_y", "log_joint", "relative_se",
           "max_share", "order_z", "factor", "factor_se", "joint_weight", "separate_weight", "first_half", "second_half")
    for name in names:
        groups = defaultdict(lambda: defaultdict(dict))
        for r in read(directory / f"{name}.tsv"):
            for s in ("language", "uniform", "page"):
                if s not in r:
                    continue
                index = int(r["block"])
                block = groups[r["capacity"], s][r["segment"], r["reading"]]
                if index in block:
                    raise ValueError("Duplicated block")
                block[index] = math.exp(float(r[s]))
        for (capacity, schedule), data in sorted(groups.items()):
            m = {"z408": 57, "z340": 68}[capacity]
            adjustment = math.perm(m, 8) * math.perm(m, 29) / math.perm(m, 32)
            factor = {}
            joint = {}
            separate = {}
            for segment, route in data:
                if segment != "xy":
                    continue
                x = list(data["x", "native" if route == "native" else "printed"].values())
                y = list(data["y", "native" if route == "long" else route].values())
                a, b = [list(data[s, route].values()) for s in ("xy", "yx")]
                if not len(x) == len(y) == len(a) == len(b):
                    raise ValueError("Inconsistent block count")
                n = len(a)
                v = a + b
                px, py, p = map(statistics.mean, (x, y, v))
                se = uncertainty(v) / p
                ratio = adjustment * p / (px * py)
                approx = ratio * math.hypot(se, uncertainty(x) / px, uncertainty(y) / py)
                joint[route] = p
                separate[route] = px * py
                halves = [statistics.mean(t) for t in (a[:n // 2] + b[:n // 2], a[n // 2:] + b[n // 2:])]
                factor[route] = (n, math.log(px), math.log(py), math.log(p), se, max(v) / sum(v),
                                 discrepancy(a, b), ratio, approx, halves)
            for route, stats in factor.items():
                weights = [joint[route] / sum(joint.values()), separate[route] / sum(separate.values())]
                halves = [stats[-1][i] / sum(row[-1][i] for row in factor.values()) for i in (0, 1)]
                yield (name, capacity, schedule, route, *stats[:-1], *weights, *halves)


if __name__ == "__main__":
    output = Path(sys.argv[1])
    write(output / "recovery.tsv", calibration(output))
    if len(sys.argv) > 2:
        write(output / "summary.tsv", summary(output, sys.argv[2:]))
