import math
import sys
from collections import defaultdict
from itertools import permutations
from pathlib import Path
from statistics import stdev

from priors import models
from recovery import averages, parse, row_scores
from report import read, write

actual = "12345"
selected = "52431"


def is_exchange(order):
    return sum(x == y for x, y in zip(order, actual, strict=True)) == 1 and all(
        order[int(x) - 1] == y for x, y in zip(order, actual, strict=True)
    )


alternatives = tuple("".join(p) for p in permutations(actual) if is_exchange(p))
columns = (
    "loss",
    "accuracy",
    "truth",
    "advantage",
    "accuracy_gain",
    "truth_gain",
    "win",
    "log_gain",
    "log_win",
    "decisive",
    "margin",
    "true_top",
    "wrong_top",
    "rse",
    "wrong_rse",
)


def selected_sites(order, part):
    if part == "private":
        return {"0"}
    if part == "shared":
        return set(actual)
    if part not in {"fixed", "moved"}:
        raise ValueError(f"Unknown group {part}")
    return {x for x, y in zip(actual, order, strict=True) if (x == y) == (part == "fixed")}


def scores(rows, indices):
    return averages([row_scores(rows[k]) for k in sorted(indices)])


def contrast(rows, other, indices):
    x, y = (scores(batch, indices) for batch in (rows, other))
    r, s = (float(batch[1]["rse"]) for batch in (rows, other))
    log = float(rows[1]["logp"]) - float(other[1]["logp"])
    loss, truth, accuracy = x[:3]
    gap = y[0] - loss
    return (
        loss,
        accuracy,
        truth,
        gap,
        accuracy - y[2],
        truth - y[1],
        float(gap > 0),
        log,
        float(log > 0),
        float(log > 2 * math.hypot(r, s)),
        abs(log),
        x[5],
        y[5],
        r,
        s,
    )


def compare(runs, previous):
    rows = runs[actual]
    if runs.keys() != {actual, *alternatives} or rows.keys() != set(range(1, 9)):
        raise ValueError("Incomplete exchange group")
    if sorted(r["site"] for r in rows.values()) != sorted("00012345"):
        raise ValueError("Invalid original link sites")
    for data in [*runs.values(), previous]:
        if data.keys() != rows.keys() or any(row["truth"] != data[k]["truth"] for k, row in rows.items()):
            raise ValueError("Different hidden answers")
        if any(
            len({r[f] for r in data.values()}) != 1
            for f in ("logp", "rse", "primary", "tier", "model", "code", "supported")
        ):
            raise ValueError("Conflicting trial metadata")
        if any(rows[1][f] != data[1][f] for f in ("primary", "tier", "model", "code", "supported")):
            raise ValueError("The case changed across trials")
        if any(
            not all(math.isfinite(x) for x in (*row_scores(r), float(r["rse"]), float(r["logp"])))
            for r in data.values()
        ):
            raise ValueError("Nonfinite observation")
    if any(any(r["site"] != data[k]["site"] for k, r in rows.items()) for data in runs.values()):
        raise ValueError("Exchange changed site numbering")
    if any((r["site"] == "0") != (previous[k]["linked"] == "0") for k, r in rows.items()):
        raise ValueError("Exchange changed shared signs")
    for part in ("shared", "fixed", "moved", "private"):
        results = []
        for order in alternatives:
            sites = selected_sites(order, part)
            indices = [k for k, r in rows.items() if r["site"] in sites]
            result = contrast(rows, runs[order], indices)
            results.append(result)
            yield part, order, result
            if order == selected:
                yield part, "repeat", contrast(rows, previous, indices)
        yield part, "mean", averages(results)


def controls(d, language):
    batches = defaultdict(lambda: defaultdict(dict))
    for row in read(d / f"exchanges-{language}.tsv"):
        code = row["code"]
        mode = "own" if code == row["model"] else "borrowed"
        key = (mode, code, int(row["start"]), int(row["partner"]))
        index = int(row["index"])
        group = batches[key][row["order"]]
        if index in group:
            raise ValueError("Repeated observation")
        group[index] = row
    for mode in ("borrowed", "own"):
        _, old = parse(d / f"recovery-{language}.tsv", mode)
        for (inventory, code, i, j), runs in sorted(batches.items()):
            if mode != inventory:
                continue
            head = runs[actual][1]
            groups = []
            if head["primary"] == "1":
                groups.extend(("primary", code))
                groups.append("supported" if head["supported"] == "1" else "excluded")
            if head["tier"] == "1":
                groups.append("exact")
            for part, label, result in compare(runs, old[code, i, j, 0]):
                for sample in groups:
                    yield (sample, mode, part, label, code, i), result


def summarize(d):
    header = ["language", "sample", "inventory", "part", "order"]
    starts = [[*header, "code", "start", "pairs", *columns]]
    report = [[*header, "starts", "pairs", *columns, "advantage_sd", "positive", "accuracy_positive"]]
    for language in models:
        grouped = defaultdict(list)
        for key, result in controls(d, language):
            grouped[key].append(result)
        batches = defaultdict(list)
        for (*key, code, i), rows in sorted(grouped.items()):
            result = averages(rows)
            if key[3] in (selected, "mean", "repeat") and key[0] in ("primary", "exact"):
                starts.append((language, *key, code, i, len(rows), *result))
            batches[tuple(key)].append((len(rows), result))
        for (sample, mode, part, order), group in sorted(batches.items()):
            n = len(group)
            count = sum(x[0] for x in group)
            design = {"primary": (55, 55), "exact": (7, 32), "z408": (20, 20), "z340": (35, 35)}
            if sample in design and (n, count) != design[sample]:
                raise ValueError(f"Unexpected controls for {sample}")
            parts = [x[1] for x in group]
            report.append(
                (
                    language,
                    sample,
                    mode,
                    part,
                    order,
                    n,
                    count,
                    *averages(parts),
                    stdev(x[3] for x in parts),
                    sum(x[3] > 0 for x in parts),
                    sum(x[4] > 0 for x in parts),
                )
            )
    write(d / "exchanges.tsv", report)
    write(d / "exchanged-starts.tsv", starts)


if __name__ == "__main__":
    summarize(Path(sys.argv[1]))
