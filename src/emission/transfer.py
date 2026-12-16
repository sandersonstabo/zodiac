import math
import sys
from collections import defaultdict
from pathlib import Path
from statistics import mean
from string import ascii_uppercase

from priors import inputs, models, sparse, standardize
from report import read, uncertainty, write

signs = "AENz0KM["
shared = "AEzM["
errors = {"z408": "0.33", "z340": "0.85"}


def distribution(path):
    data = defaultdict(lambda: defaultdict(dict))
    logs = {}
    for r in read(path):
        mode = (r["inventory"], int(r["ratio"]), int(r["rotation"]))
        letters = data[mode][r["sign"]]
        if r["letter"] in letters:
            raise ValueError("Redundant prediction")
        letters[r["letter"]] = tuple(float(r[k]) for k in ("p", "se", "first", "second"))
        log = tuple(float(r[k]) for k in ("logp", "rse", "max_share"))
        if logs.setdefault(mode, log) != log:
            raise ValueError("Conflicting likelihoods")
    expected = {(i, b, j) for i in errors for b in (0, 4, 2) for j in range(5)} | {("alone", 0, -1)}
    if data.keys() != expected:
        raise ValueError("Missing link comparison")
    for rows in data.values():
        if set(rows) != set(signs):
            raise ValueError("Missing sign")
        for table in rows.values():
            if set(table) != set(ascii_uppercase):
                raise ValueError("Missing letter")
            for i in [0, 2, 3]:
                if not math.isclose(math.fsum(row[i] for row in table.values()), 1.0, abs_tol=1.0e-9):
                    raise ValueError("Incomplete distribution")
    return data, logs


def tv(p, q, i=0, j=0):
    return 0.5 * math.fsum(abs(r[i] - q[a][j]) for a, r in p.items())


def best(p, i=0):
    return max(p, key=lambda a: p[a][i])


def analyze(d, model):
    data, logs = distribution(d / f"transfer-{model}.tsv")
    alone = data["alone", 0, -1]
    base = math.exp(logs["alone", 0, -1][0])
    gap = max(abs(base / float(v["8/8"]["mass"]) - 1) for v in sparse(d, model, "reset").values())
    if gap > 1.0e-8:
        raise ValueError("Baseline mass disagreement")
    verify = inputs(d, model, "direct")
    prediction = []
    comparison = []
    for i, e in errors.items():
        fixed = [float(r["xy"]) for r in verify[i, e]["8/8"]]
        for b in (0, 4, 2):
            pattern = (model, i, b)
            truth = data[i, b, 0]
            prior_log, err, peak = logs[i, b, 0]
            controls = [data[i, b, j] for j in range(1, 5)]
            competitors = [logs[i, b, j] for j in range(1, 5)]
            top, k = max((t[0], j) for j, t in enumerate(competitors, 1))
            ratio = math.exp(prior_log - top)
            rel = math.hypot(err, competitors[k - 1][1])
            rank = 1 + sum(t[0] > prior_log for t in competitors)
            pool = math.fsum(math.exp(t[0] - prior_log) for t in competitors)
            baseline = math.log(mean(fixed)) if b == 0 else ""
            z = (
                standardize(math.exp(prior_log), mean(fixed), err * math.exp(prior_log), uncertainty(fixed))
                if b == 0
                else ""
            )

            def avg(subset, truth=truth):
                return mean(tv(truth[s], alone[s]) for s in subset)

            comparison.append(
                (
                    *pattern,
                    gap,
                    prior_log,
                    err,
                    peak,
                    rank,
                    k,
                    top,
                    ratio,
                    ratio * rel,
                    1 / (1 + pool),
                    baseline,
                    z,
                    avg(shared),
                    avg("N0K"),
                    *(v[0] for v in competitors),
                )
            )
            for s in signs:
                p, q = truth[s], alone[s]
                a = best(p)
                opposite = [r[s] for r in controls]
                predicted = [v[a][0] for v in opposite]
                prediction.append(
                    (
                        *pattern,
                        s,
                        int(s in shared),
                        best(q),
                        q[best(q)][0],
                        a,
                        *p[a],
                        best(p, 2),
                        best(p, 3),
                        q[a][0],
                        min(predicted),
                        mean(predicted),
                        max(predicted),
                        sum(best(v) == a for v in opposite),
                        tv(p, q),
                        tv(p, p, 2, 3),
                        mean(tv(v, q) for v in opposite),
                    )
                )
    return prediction, comparison


def analyze_all(d):
    forecasts = [
        (
            "model",
            "inventory",
            "ratio",
            "sign",
            "shared",
            "alone",
            "alone_mass",
            "mode",
            "p",
            "se",
            "first",
            "second",
            "first_mode",
            "second_mode",
            "prior",
            "wrong_min",
            "wrong_mean",
            "wrong_max",
            "wrong_wins",
            "tv",
            "halves_tv",
            "wrong_tv",
        )
    ]
    comparisons = [
        (
            "model",
            "inventory",
            "ratio",
            "relative_gap",
            "log_joint",
            "rse",
            "max_share",
            "rank",
            "best_wrong",
            "best_wrong_log",
            "relative",
            "relative_se",
            "share",
            "previous",
            "previous_z",
            "linked_tv",
            "other_tv",
            "log1",
            "log2",
            "log3",
            "log4",
        )
    ]
    for model in models:
        a, b = analyze(d, model)
        forecasts.extend(a)
        comparisons.extend(b)
    write(d / "forecasts.tsv", forecasts)
    write(d / "rotated.tsv", comparisons)


if __name__ == "__main__":
    analyze_all(Path(sys.argv[1]))
