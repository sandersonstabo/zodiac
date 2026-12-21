import math
import statistics as st
import sys
from collections import defaultdict
from itertools import groupby
from pathlib import Path

from compare import ratio
from priors import models
from report import read, write

positions = (
    "job",
    "code",
    "start",
    "partner",
    "x",
    "y",
    "candidates",
    "nx",
    "ny",
    "links",
    "inventory",
    "supported",
    "left",
    "right",
)
raw = (
    "match",
    "one",
    "three",
    "five",
    "ofthe",
    "onthe",
    "inthe",
    "any_of",
    "any_common",
    "truth_x",
    "truth_y",
    "truth_pair",
    "x_of",
    "y_of",
    "x_common",
    "y_common",
)
derived = ("share_of", "share_three", "other", "without_of", "without_three")
comparisons = ("match", "product", "without_of", "without_three", "other")


def describe(values):
    weights = [w for _, w in values]
    amounts = [v for v, _ in values]
    n = len(weights) // 2
    p, se = ratio(amounts, weights)
    first = sum(amounts[:n]) / sum(weights[:n])
    second = sum(amounts[n:]) / sum(weights[n:])
    mass = sum(amounts)
    return p, se, first, second, max(amounts) / mass if mass else 0.0


def pairs(row):
    result = {}
    for entry in row["leaders"].split(","):
        if not entry:
            continue
        word, p = entry.split("=")
        if word in result or len(word) != 5 or not word.isascii() or not word.isalpha() or not word.isupper():
            raise ValueError("Invalid repeat name")
        result[word] = float(p)
    return result


def score(records):
    weights = [math.exp(float(row["log"])) for row in records]
    values = defaultdict(list)
    leaders = [pairs(r) for r in records]
    for i, (w, r) in enumerate(zip(weights, records, strict=True)):
        m = {k: float(r[k]) for k in raw}
        three = m["ofthe"] + m["onthe"] + m["inthe"]
        if not w > 0 or not math.isfinite(w) or list(leaders[i]) != list(leaders[0]):
            raise ValueError("Incompatible output")
        if sum(leaders[i].values()) > m["match"] + 1e-10:
            raise ArithmeticError("Invalid list of repeats")

        def add(k, p, q=1.0, w=w):
            if not -1e-10 <= p <= q + 1e-10 <= 1.000000001:
                raise ValueError("Invalid probability")
            values[k].append((w * max(p, 0), w * max(q, 0)))

        for k, a in m.items():
            add(k, a)
        add("share_of", m["ofthe"], m["match"])
        add("share_three", three, m["match"])
        add("other", m["match"] - three)
        add("without_of", m["match"] - m["ofthe"], 1 - m["any_of"])
        add("without_three", m["match"] - three, 1 - m["any_common"])
        for word, p in leaders[i].items():
            add(("mass", word), p)
            add(("share", word), p, m["match"])
    results = {}
    for k, v in values.items():
        n = len(v) // 2
        if all(sum(q for _, q in half) > 0 for half in (v[:n], v[n:])):
            results[k] = describe(v)
        elif k in ("share_of", "share_three") or isinstance(k, tuple):
            results[k] = ("", "", "", "", "")
        else:
            raise ArithmeticError("Undefined probability")
    peak = max(weights) / sum(weights)
    top = list(leaders[0])
    return results, peak, top


def measures(positive, negative, base):
    a, b = len(positive), len(negative)
    if not a or not b:
        raise ValueError("Both classes are needed")
    n = a + b
    errors = [(1 - x) ** 2 for x in positive] + [x * x for x in negative]
    return (
        st.mean((x > y) + 0.5 * (x == y) for x in positive for y in negative),
        st.mean(errors),
        a / n,
        (a * b) / (n * n),
        st.mean(positive),
        st.median(positive),
        max(positive),
        st.mean(negative),
        st.median(negative),
        max(negative),
        sum(x >= p for x, p in zip(positive + negative, base, strict=True) if p >= 0),
        sum(x >= p for x, p in zip(positive, base[:a], strict=True)),
        sum(x >= p for x, p in zip(negative, base[a:], strict=True)),
    )


def endpoints(row, split):
    out = {k: v[split] for k, v in row.items() if k in comparisons}
    out["product"] = math.prod(row[k][split] for k in ("one", "three", "five"))
    return out


def diagnostic(vals, targets):
    for own in (False, True):
        for source in ("either", "z408", "z340"):
            selected = [
                (r, z)
                for r, z in vals
                if ((r["inventory"] == r["code"]) == own and source in ("either", r["code"]))
            ]
            truth = [(r, z) for r, z in selected if r["left"] == r["right"]]
            false = [(r, z) for r, z in selected if r["left"] != r["right"]]
            for split in (0, 2, 3):
                data = [(endpoints(z, split), endpoints(targets[r["inventory"]], split)) for r, z in truth + false]
                for method in comparisons:
                    a = [row[0][method] for row in data]
                    t = [row[1][method] for row in data]
                    yield (
                        "own" if own else "borrowed",
                        source,
                        ("all", "", "first", "second")[split],
                        method,
                        len(truth),
                        len(false),
                        sum(int(r["supported"]) for r, _ in selected),
                        sum(int(r["supported"]) for r, _ in truth),
                        *measures(a[: len(truth)], a[len(truth) :], t),
                    )


def summaries(directory, used, baseline):
    prefix = "replica-" if baseline else ""
    reference = {}
    names = ("mean", "se", "first", "second", "peak")
    sites = [
        (
            "model",
            *positions,
            "usage",
            "first_site",
            "second_site",
            "peak_weight",
            "best",
            "best_mass",
            *(v + s for v in raw + derived for s in ("", "_se", "_first", "_second", "_peak")),
        )
    ]
    diagnostic_rows = [
        (
            "model",
            "usage",
            "source",
            "part",
            "metric",
            "positive",
            "negative",
            "supported",
            "positive_supported",
            "auc",
            "brier",
            "zero",
            "frequency",
            "p_mean",
            "p_med",
            "p_max",
            "n_mean",
            "n_med",
            "n_max",
            "above",
            "true_above",
            "false_above",
        )
    ]
    words = [("model", "inventory", "rank", "word", *names, *("share_" + n for n in names))]
    check = [("model", "inventory", "quantity", "current", "se", "previous", "previous_se", "z")]
    past = {
        (r["model"], r["inventory"]): r for r in read(directory / "runs-summary.tsv") if r["variant"] == "printed"
    }
    for model in models:
        samples = []
        targets = {}
        for kind in ("target", "known"):
            source = {"target": "confirm", "known": "refined"}[kind] if baseline else kind
            jobs = 0
            for job, g in groupby(read(directory / f"gaps-{source}-{model}.tsv"), lambda r: int(r["job"])):
                rows = list(g)
                head = rows[0]
                seed = head["seed"]
                n = {"confirm": 512, "refined": 128, "target": 128, "known": 32}[source]
                if [int(r["block"]) for r in rows] != list(range(n)) or job != jobs or seed in used:
                    raise ValueError("Invalid groups")
                if any(r[k] != head[k] for k in positions + ("seed",) for r in rows):
                    raise ValueError("Mixed observations")
                used.add(seed)
                jobs += 1
                values, peak, leaders = score(rows)
                inv = head["inventory"]
                if kind == "target":
                    usage = kind
                    start, end = int(head["x"]), int(head["y"])
                    targets[inv] = values
                    for j, w in enumerate(leaders, 1):
                        words.append((model, inv, j, w, *values["mass", w], *values["share", w]))
                    for key, other, error in (("match", "five", "se5"), ("ofthe", "ofthe_and_five", "bound_of")):
                        m, se = values[key][:2]
                        pm, ps = (float(past[model, inv][k]) for k in (other, error))
                        check.append((model, inv, key, m, se, pm, ps, (m - pm) / math.hypot(se, ps)))
                else:
                    start, end = int(head["start"]) + int(head["x"]) - 1, int(head["partner"]) + int(head["y"]) - 1
                    usage = "own" if inv == head["code"] else "borrowed"
                    samples.append((head, values))
                top = leaders[0] if leaders else ""
                sites.append(
                    (
                        model,
                        *(head[k] for k in positions),
                        usage,
                        start,
                        end,
                        peak,
                        top,
                        values["mass", top][0] if top else 0,
                        *(x for k in raw + derived for x in values[k]),
                    )
                )
            if jobs != (2 if kind == "target" else 172):
                raise ValueError("Incomplete series")
        reference[model] = targets
        diagnostic_rows.extend((model, *row) for row in diagnostic(samples, baseline.get(model, targets)))
    for suffix, rows in (("sites", sites), ("scores", diagnostic_rows), ("words", words), ("check", check)):
        write(directory / f"gaps-{prefix}{suffix}.tsv", rows)
    return reference


def precision(directory):
    rows = [
        (
            "model",
            "job",
            "code",
            "inventory",
            "trial",
            "left",
            "right",
            "quantity",
            "first",
            "se",
            "second",
            "second_se",
            "difference",
            "z",
            "peak",
            "second_peak",
            "leader",
            "second_leader",
        )
    ]
    for a, b in zip(read(directory / "gaps-sites.tsv"), read(directory / "gaps-replica-sites.tsv"), strict=True):
        if any(a[i] != b[i] for i in ("model", *positions)):
            raise ValueError("Changed context")
        for i in ("match", "ofthe", "without_of", "without_three", "truth_x", "truth_y", "truth_pair"):
            x, s, y, t = (float(row[j]) for row in (a, b) for j in (i, i + "_se"))
            se = math.hypot(s, t)
            rows.append(
                (
                    a["model"],
                    a["job"],
                    a["code"],
                    a["inventory"],
                    a["usage"],
                    a["left"],
                    a["right"],
                    i,
                    x,
                    s,
                    y,
                    t,
                    y - x,
                    (y - x) / se if se else "",
                    a["peak_weight"],
                    b["peak_weight"],
                    a["best"],
                    b["best"],
                )
            )
    write(directory / "gaps-precision.tsv", rows)


def further(directory, used):
    head = [
        (
            "model",
            *positions,
            "peak_weight",
            "best",
            "best_mass",
            *(v + s for v in raw + derived for s in ("", "_se", "_first", "_second", "_peak")),
        )
    ]
    control = {
        (row["model"], int(row["job"])): row
        for row in read(directory / "gaps-replica-sites.tsv")
        if row["usage"] != "target"
    }
    for model in ("brown5", "books5"):
        for job in (26, 47, 108):
            rows = list(read(directory / f"gaps-recheck-{model}-{job}.tsv"))
            if [int(row["block"]) for row in rows] != list(range(256)):
                raise ValueError("Incomplete recheck")
            ref = control[model, job]
            seed = rows[0]["seed"]
            if seed in used or any(
                row["seed"] != seed or any(row[k] != ref[k] for k in positions) for row in rows
            ):
                raise ValueError("Changed control or duplicated randomness")
            used.add(seed)
            values, peak, words = score(rows)
            leader = words[0] if words else ""
            head.append(
                (
                    model,
                    *(ref[k] for k in positions),
                    peak,
                    leader,
                    values["mass", leader][0] if leader else 0,
                    *(x for k in raw + derived for x in values[k]),
                )
            )
    write(directory / "gaps-rechecks.tsv", head)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    used = set()
    baseline = summaries(path, used, {})
    summaries(path, used, baseline)
    precision(path)
    further(path, used)
