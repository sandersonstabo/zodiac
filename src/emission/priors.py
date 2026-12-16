import math
import statistics
import sys
from collections import defaultdict
from pathlib import Path

from compare import ratio
from report import read, uncertainty, write


nodes = ("0/8", "1/8", "2/8", "4/8", "6/8", "7/8", "8/8")
uniform = dict(zip(nodes, [549, 2048, 2016, 4004, 2016, 2048, 549], strict=True))
endpoints = {"0/8": 1, "8/8": 1}
models = ("brown3", "books3", "brown5", "books5")
schedules = {("z408", "0.33"): "language", ("z408", "1"): "uniform",
             ("z340", "0.85"): "language", ("z340", "1"): "uniform", ("z340", "0.66"): "page"}


def sparse(directory, model, context):
    result = defaultdict(dict)
    for r in read(directory / f"sparse-{model}-{context}.tsv"):
        rows = result[r["capacity"], r["error"]]
        if r["reference"] != model or r["context"] != context or r["q"] in rows:
            raise ValueError("Inconsistent sparse grid")
        rows[r["q"]] = r
    if result.keys() != schedules.keys() or any(set(v) != set(nodes) | {"flat", "endpoints"} for v in result.values()):
        raise ValueError("Missing knot or inventory")
    return result


def combine(weights, values):
    return math.fsum(w * values[q] for q, w in weights.items()) / sum(weights.values())


def effects(directory):
    yield ("reference", "context", "capacity", "error", "simple_over_full", "flat_over_full", "peak_q",
           "knots_increasing", "am", "peak", "one_change", "two_changes", "full_trigrams", "flat_trigrams",
           "endpoint_trigrams", "flat_one_change", "flat_two_changes")
    for model in models:
        for ctx in (["reset", "after"] if model.endswith("5") else ["reset"]):
            for key, rows in sparse(directory, model, ctx).items():
                totals = {q: float(r["mass"]) for q, r in rows.items()}
                for name, weights in [("flat", uniform), ("endpoints", endpoints)]:
                    if not math.isclose(combine(weights, totals), totals[name], rel_tol=1e-12):
                        raise ValueError("Averaged mass check failed")
                    for event in ("NOT_MAN", "distance1", "distance2"):
                        events = {q: totals[q] * float(r[event]) for q, r in rows.items()}
                        if not math.isclose(combine(weights, events), events[name], rel_tol=1e-12):
                            raise ValueError("Averaged event check failed")
                one = rows["8/8"]
                if float(one["NOT_MAN"]):
                    raise ValueError("A one-sign assignment realizes both anchors")
                yield (model, ctx, *key, totals["8/8"] / totals["0/8"], totals["flat"] / totals["0/8"],
                       max(nodes, key=totals.get), int(all(totals[a] < totals[b] for a, b in zip(nodes, nodes[1:]))),
                       one["am"], float(one["peak"]), float(one["distance1"]), float(one["distance2"]),
                       *(float(rows[q]["NOT_MAN"]) for q in ("0/8", "flat", "endpoints")),
                       float(rows["flat"]["distance1"]), float(rows["flat"]["distance2"]))


def inputs(directory, model, method):
    results = defaultdict(lambda: defaultdict(list))
    for r in read(directory / f"joint-{method}-{model}.tsv"):
        blocks = results[r["capacity"], r["error"]][r["q"]]
        if int(r["group"]) != len(blocks):
            raise ValueError("Broken group sequence")
        blocks.append(r)
    merging = method == "merge"
    long = model.endswith("5")
    n = 64 if merging else 160 if long else 128
    expected = {"8/8"} if merging else set(endpoints if long else nodes)
    if results.keys() != schedules.keys() or any(set(g) != expected for g in results.values()):
        raise ValueError("Missing joint fits")
    if any(len(arr) != n for g in results.values() for arr in g.values()):
        raise ValueError("Incomplete joint fits")
    return results


def mixture(rows, weights, label):
    return [combine(weights, {q: float(rows[q][i][label]) for q in weights})
            for i in range(len(next(iter(rows.values()))))]


def standardize(a, b, se, other_se=0):
    return (a - b) / math.hypot(se, other_se)


def assessments(directory, selected):
    yield ("reference", "capacity", "error", "method", "q", "groups", "x_z", "log_joint", "relative_se",
           "factor", "se", "factor_sampled", "max_share", "order_z", "xy", "yx", "positive", "positive_se",
           "earlier", "earlier_se", "gap_z", "loo_min", "loo_max")
    previous = {(r["reference"], r["capacity"], r["schedule"]): (float(r["exact"]), float(r["exact_se"]))
                for r in read(directory / "merged.tsv") if r["route"] == "printed"}
    for model in selected:
        table = sparse(directory, model, "reset")
        checks = {}
        for method in (["direct"] if model.endswith("5") else ["merge", "direct"]):
            for key, grouped in inputs(directory, model, method).items():
                m = {"z408": 57, "z340": 68}[key[0]]
                scale = math.perm(m, 8) / math.perm(m - 29, 3)
                settings = {q: {q: 1} for q in grouped}
                if method == "direct":
                    settings["endpoints"] = endpoints
                    if len(grouped) == 7:
                        settings["flat"] = uniform
                for name, weights in settings.items():
                    exact_x = float(table[key][name]["mass"])
                    x, y = [mixture(grouped, weights, k) for k in ("x", "y")]
                    norm = [exact_x * t for t in y]
                    x_z = standardize(statistics.mean(x), exact_x, uncertainty(x))
                    check = order = forward = backward = pos = pos_se = old = old_se = ""
                    if method == "merge":
                        joint = mixture(grouped, weights, "exact")
                        pos, pos_se = ratio(mixture(grouped, weights, "positive"), norm)
                    else:
                        a, b = [mixture(grouped, weights, k) for k in ("xy", "yx")]
                        joint = [scale * (j + k) / 2 for j, k in zip(a, b, strict=True)]
                        order = standardize(statistics.mean(a), statistics.mean(b), uncertainty(a), uncertainty(b))
                        forward, backward = (scale * statistics.mean(t) / statistics.mean(norm) for t in (a, b))
                    mu = statistics.mean(joint)
                    p, se = ratio(joint, norm)
                    if method == "merge":
                        checks[key] = p, se
                    elif name == "0/8" or name == "8/8" and key in checks:
                        old, old_se = previous[model, key[0], schedules[key]] if name == "0/8" else checks[key]
                        check = standardize(p, old, se, old_se)
                    num, den = sum(joint), sum(norm)
                    loo = [(num - t) / (den - u) for t, u in zip(joint, norm, strict=True)]
                    yield (model, *key, method, name, len(x), x_z, math.log(mu / scale), uncertainty(joint) / mu,
                           p, se, mu / (statistics.mean(x) * statistics.mean(y)), max(joint) / num,
                           order, forward, backward, pos, pos_se, old, old_se, check, min(loo), max(loo))


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    if sys.argv[2] == "effects":
        write(folder / "effects.tsv", effects(folder))
    elif sys.argv[2] == "joint":
        write(folder / "joint.tsv", assessments(folder, models))
    else:
        raise ValueError("Expected effects or joint")
