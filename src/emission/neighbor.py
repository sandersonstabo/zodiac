import math
import sys
from collections import defaultdict
from itertools import permutations
from pathlib import Path
from statistics import fmean, median

from priors import models
from report import read, write

matching = {"short": "132", "adjacent": "213", "distant": "321", "across": "21"}
fields = ("short_log", "short_rse", "log", "rse", "peak", "first", "second")
sizes = {"short": 31, "adjacent": 53, "distant": 41}


def normalized(s):
    ids = {letter: chr(65 + k) for k, letter in enumerate(dict.fromkeys(s))}
    return "".join(ids[c] for c in s)


def alternatives(n):
    return {"".join(p) for p in permutations("123"[:n])}


def altered(pattern, sites, order):
    if order not in alternatives(len(sites)) or len(sites) != len(set(sites)) or len(sites) not in {2, 3}:
        raise ValueError("Invalid site exchange")
    out = list(pattern)
    for i, j in zip(sites, order, strict=True):
        out[i] = pattern[sites[int(j) - 1]]
    return normalized("".join(out))


def parse(path, target):
    trials = defaultdict(dict)
    observations = {}
    original = {}
    seeds = {}
    for row in read(path):
        test, order = row["test"], row["order"]
        condition = row["code"], int(row["start"]), int(row["partner"]), row["inventory"]
        if target != (condition[0] == "target") or condition[0] == condition[-1]:
            raise ValueError("Incorrect inventory")
        if test not in matching or not target and test == "across":
            raise ValueError("Unknown neighborhood")
        trial = trials[*condition, test]
        if order in trial:
            raise ValueError("Repeated order")
        seed = int(row["seed"])
        if seeds.setdefault(condition, seed) != seed:
            raise ValueError("Different streams inside one trial")
        pattern = row["pattern"]
        scores = {k: float(row[k]) for k in fields}
        if (
            not all(math.isfinite(v) for v in scores.values())
            or not 0 < scores["peak"] <= 1
            or min(scores["rse"], scores["short_rse"]) < 0
        ):
            raise ValueError("Invalid likelihood")
        if (
            abs(math.exp(scores["first"] - scores["log"]) + math.exp(scores["second"] - scores["log"]) - 2)
            > 1.0e-10
        ):
            raise ValueError("Invalid halves")
        value = (row["index"], scores)
        if observations.setdefault((condition, pattern), value) != value:
            raise ValueError("Scores differ on equivalent patterns")
        offset = 0 if test == "short" else 13
        sites = tuple(int(i) - 1 + offset for i in row["sites"].split(","))
        if (
            len(pattern) != 45
            or normalized(pattern) != pattern
            or any(i < offset or i >= (13 if not offset else 45) for i in sites)
        ):
            raise ValueError("Invalid observed positions")
        trial[order] = dict(scores, pattern=pattern, sites=sites)
        if order == "123"[: len(sites)] and original.setdefault(condition, pattern) != pattern:
            raise ValueError("Different unaltered observations")
    for (*condition, test), rows in trials.items():
        identity = "123"[: len(matching[test])]
        if rows.keys() != alternatives(len(identity)):
            raise ValueError("Missing orders")
        initial = rows[identity]
        for order, row in rows.items():
            if (
                row["sites"] != initial["sites"]
                or altered(initial["pattern"], row["sites"], order) != row["pattern"]
            ):
                raise ValueError("A different exchange was tested")
            if test != "short" and row["short_log"] != initial["short_log"]:
                raise ValueError("Y altered the standalone estimate")
    counts = {t: sum(k[-1] == t for k in trials) for t in matching if target or t != "across"}
    if counts != ({k: 2 for k in matching} if target else sizes):
        raise ValueError(f"Unexpected control counts {counts}")
    return trials


def ranking(rows, choices, truth, field="log"):
    scores = {k: rows[k][field] for k in choices}
    rank = 1 + sum(x > scores[truth] for x in scores.values())
    ties = sum(x == scores[truth] for x in scores.values())
    return rank, ties, (1 / ties if rank == 1 else 0)


def change(rows, test):
    wrong = matching[test]
    original = "123"[: len(wrong)]
    a, b = rows[original], rows[wrong]

    def diff(k):
        return b[k] - a[k]

    repairs = [original, wrong] if test == "across" else [original, wrong, "231", "312"]
    rank, ties, credit = ranking(rows, repairs, original)
    full, allties, allcredit = ranking(rows, rows, original)
    best = max(rows, key=lambda k: rows[k]["log"])
    return {
        "short": math.exp(diff("short_log")),
        "relative": math.exp(diff("log")),
        "first": math.exp(diff("first")),
        "second": math.exp(diff("second")),
        "sum_se": a["rse"] + b["rse"],
        "peak": max(a["peak"], b["peak"]),
        "win": int(diff("log") < 0),
        "tie": int(diff("log") == 0),
        "short_win": int(diff("short_log") < 0),
        "rank": rank,
        "ties": ties,
        "credit": credit,
        "full_rank": full,
        "full_ties": allties,
        "full_credit": allcredit,
        "distinct": len({r["pattern"] for r in rows.values()}),
        "best": best,
        "best_ratio": math.exp(rows[best]["log"] - a["log"]),
    }


def report(d):
    outcomes = []
    summary = []
    target = []
    structure = None
    pooled = defaultdict(dict)
    previous = None
    for model in models:
        actual = parse(d / f"neighbor-target-{model}.tsv", True)
        control = parse(d / f"neighbor-solved-{model}.tsv", False)
        shapes = {k: (v["123"]["pattern"], v["123"]["sites"]) for k, v in control.items()}
        if previous is not None and previous != shapes:
            raise ValueError("Unmatched control groups")
        previous = shapes
        ratios = {}
        for key, rows in actual.items():
            test = key[-1]
            initial = rows["123"[: len(matching[test])]]
            for order, v in sorted(rows.items()):
                vals = tuple(math.exp(v[k] - initial[k]) for k in ("short_log", "log", "first", "second"))
                target.append(
                    (
                        model,
                        key[3],
                        test,
                        order,
                        int(order == matching[test]),
                        *vals,
                        v["rse"] + initial["rse"],
                        v["peak"],
                    )
                )
            ratios[key[3], test] = change(rows, test)["relative"]
        groups = defaultdict(list)
        for sample in (control, actual):
            for key, rows in sorted(sample.items()):
                result = change(rows, key[-1])
                structure = list(result)
                outcomes.append((model, *key, *result.values()))
                if sample is control:
                    result["exception"] = int(result["relative"] >= ratios[key[3], key[4]])
                    groups[key[-1]].append(result)
                    pooled[key][model] = result
        for test, rows in groups.items():

            def total(k, rows=rows):
                return sum(r[k] for r in rows)

            summary.append(
                (
                    model,
                    test,
                    len(rows),
                    *(total(k) for k in ("win", "tie", "exception", "credit", "full_credit")),
                    sum(r["ties"] > 1 for r in rows),
                    sum(r["full_ties"] > 1 for r in rows),
                    total("short_win") if test == "short" else "",
                    median(r["relative"] for r in rows),
                    max(r["relative"] for r in rows),
                    fmean(r["sum_se"] for r in rows),
                    max(r["peak"] for r in rows),
                )
            )
    write(
        d / "neighbor-trials.tsv",
        [("model", "code", "start", "partner", "inventory", "test", *structure), *outcomes],
    )
    write(
        d / "neighbor-scores.tsv",
        [
            (
                "model",
                "inventory",
                "test",
                "order",
                "selected",
                "short",
                "relative",
                "first",
                "second",
                "sum_se",
                "peak",
            ),
            *target,
        ],
    )
    write(
        d / "neighbor-recovery.tsv",
        [
            (
                "model",
                "test",
                "cases",
                "win",
                "tie",
                "exception",
                "credit",
                "full_credit",
                "ties",
                "full_ties",
                "short_win",
                "median_ratio",
                "high_ratio",
                "mean_sum_se",
                "peak",
            ),
            *summary,
        ],
    )
    repeat = [
        (
            "code",
            "start",
            "partner",
            "inventory",
            "test",
            "correct",
            "agree_halves",
            "larger",
            "peak",
            "min_ratio",
            "max_ratio",
        )
    ]
    for key, rows in sorted(pooled.items()):
        data = list(rows.values())
        repeat.append(
            (
                *key,
                sum(r["win"] for r in data),
                sum((r["first"] - 1) * (r["second"] - 1) > 0 for r in data),
                sum(r["exception"] for r in data),
                max(r["peak"] for r in data),
                min(r["relative"] for r in data),
                max(r["relative"] for r in data),
            )
        )
    write(d / "neighbor-repeat.tsv", repeat)


if __name__ == "__main__":
    report(Path(sys.argv[1]))
