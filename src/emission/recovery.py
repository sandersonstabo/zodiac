import math
import statistics
import sys
from collections import defaultdict
from pathlib import Path
from statistics import fmean

from priors import models
from report import read, write


def row_scores(r):
    return (
        float(r["score"]),
        float(r["probability"]),
        float(r["truth"] == r["top"]),
        float(r["rank"]),
        float(r["tv"]),
        float(r["first"] == r["second"]),
    )


def averages(rows):
    return tuple(fmean(col) for col in zip(*rows, strict=True))


def parse(path, mode):
    actual = defaultdict(dict)
    alone = defaultdict(dict)
    for r in read(path):
        own = r["code"] == r["model"]
        if mode in ("own", "borrowed"):
            if own != (mode == "own"):
                continue
        elif own or r["supported"] != "1":
            raise ValueError(f"Unexpected inventory in {path}")
        cipher = r["code"]
        i, j, k, rotation = (int(r[x]) for x in ("start", "partner", "index", "rotation"))
        values = row_scores(r)
        if not all(math.isfinite(x) for x in values) or not 0 <= values[1] <= 1 or not 1 <= values[3] <= 26:
            raise ValueError(f"Invalid prediction at {i}, {j}")
        if rotation == -1:
            if r["primary"] != "1" or k in alone[cipher, i]:
                raise ValueError("Invalid standalone control")
            alone[cipher, i][k] = r
            continue
        target = actual[cipher, i, j, rotation]
        if k in target:
            raise ValueError(f"Repeated sign in {path}")
        target[k] = r
    if len(alone) != 55 or len(actual) != 400:
        raise ValueError(f"Incomplete controls for {path}, {mode}")
    return alone, actual


def pairwise(row):
    alone, actual = row
    base, full, decoys = alone, actual[0], actual[1:]
    values = []
    for data in [base, *actual]:
        if data.keys() != set(range(1, 9)) or any(r["truth"] != base[k]["truth"] for k, r in data.items()):
            raise ValueError("A control changed the hidden X letter")
        values.append([row_scores(data[k]) for k in range(1, 9)])
    head = full[1]
    case = int(head["primary"]), int(head["tier"]), int(head["supported"])
    for data in actual:
        if (
            any(data[k]["linked"] != r["linked"] for k, r in full.items())
            or len({r["logp"] for r in data.values()}) != 1
        ):
            raise ValueError("Control inconsistency")
    p = float(head["logp"])
    wrong = [float(d[1]["logp"]) for d in decoys]
    rank = 1 + sum(x > p for x in wrong)
    margin = p - math.log(fmean(math.exp(x) for x in wrong))
    stability = (float(head["rse"]), float(head["max_share"]), float(head["logp"]))
    for linked in (True, False):
        selected = [i - 1 for i, r in full.items() if (r["linked"] == "1") == linked]
        if len(selected) != (5 if linked else 3):
            raise ValueError("Incorrect count of linked signs")
        x, y, *z = (averages([run[j] for j in selected]) for run in values)
        mixed = averages(z)
        scores = (*x, *y, *mixed, x[0] - y[0], mixed[0] - y[0], rank, int(rank == 1), margin, *stability)
        yield case, "linked" if linked else "private", scores


fields = ["score", "truth", "accuracy", "rank", "tv", "agreement"]
metrics = [f"{prefix}_{k}" for prefix in ("x", "pair", "rotated") for k in fields] + [
    "gain",
    "over_wrong",
    "link_rank",
    "best_links",
    "log_gain",
    "rse",
    "max_share",
    "logp",
]
score_index = metrics.index("gain")
evidence_index = metrics.index("logp")


def organize(d, model, modes):
    trial = {}
    for mode in modes:
        prefix = "recovery" if mode in ("own", "borrowed") else mode
        alone, both = parse(d / f"{prefix}-{model}.tsv", mode)
        for code, i, j, rotation in sorted(both):
            if rotation:
                continue
            rows = alone[code, i], [both[code, i, j, t] for t in range(5)]
            for (primary, tier, possible), part, scores in pairwise(rows):
                trial[mode, code, i, j, part] = primary, tier, possible, scores
    groups = defaultdict(list)
    for (mode, code, i, j, part), (primary, tier, possible, scores) in trial.items():
        p, t, support, borrowed = trial["borrowed", code, i, j, part]
        if (p, t) != (primary, tier):
            raise ValueError("Different samples under different inventories")
        diff = borrowed[fields.index("score") + len(fields)] - scores[fields.index("score") + len(fields)]
        delta = scores[evidence_index] - borrowed[evidence_index]
        for label, keep in (
            ("primary", primary),
            ("exact", tier == 1),
            ("supported", primary and support),
            ("excluded", primary and not support),
            ("z408", primary and code == "z408"),
            ("z340", primary and code == "z340"),
        ):
            if keep:
                groups[label, mode, part, code, i].append((possible, *scores, diff, delta))
    return groups


def collect(d, models, modes):
    detail = []
    aggregate = []
    names = ["support", *metrics, "vs_borrowed", "logp_vs_borrowed"]
    for model in models:
        groups = organize(d, model, modes)
        batches = defaultdict(list)
        for (label, mode, part, code, i), rows in sorted(groups.items()):
            averaged = averages(rows)
            detail.append((model, label, mode, part, code, i, len(rows), *averaged))
            batches[label, mode, part].append((code, i, len(rows), averaged))
        for (label, mode, part), examples in sorted(batches.items()):
            n = len(examples)
            count = sum(r[2] for r in examples)
            if label == "primary" and (n, count) != (55, 55) or label == "exact" and (n, count) != (7, 32):
                raise ValueError("Control design changed")
            combined = averages([r[3] for r in examples])

            def extremes(index, examples=examples):
                values = [(r[3][index], r[0], r[1]) for r in examples]
                lo, hi = min(values), max(values)
                return (sum(x > 0 for x, _, _ in values), statistics.stdev(x for x, _, _ in values), *lo, *hi)

            aggregate.append(
                (
                    model,
                    label,
                    mode,
                    part,
                    n,
                    count,
                    *combined,
                    *extremes(score_index + 1),
                    *extremes(len(names) - 2),
                )
            )
    stem = ("language", "sample", "inventory", "part")
    ext = [
        f"{name}_{col}"
        for name in ("gain", "improvement")
        for col in ("positive", "sd", "low", "low_code", "low_start", "high", "high_code", "high_start")
    ]
    write(d / "blinded.tsv", [(*stem, "code", "start", "pairs", *names), *detail])
    write(d / "performance.tsv", [(*stem, "starts", "pairs", *names, *ext), *aggregate])


if __name__ == "__main__":
    collect(Path(sys.argv[1]), models, ("borrowed", "own", "capacity4", "capacity2"))
