import math
import sys
from collections import defaultdict
from itertools import permutations
from pathlib import Path
from statistics import mean

from compare import ratio
from priors import models, sparse, standardize
from report import read, uncertainty, write
from transfer import distribution, errors


def structure(raw):
    x, y = ("".join((raw / f"{code}.txt").read_text().split()) for code in ("z13", "z32"))
    first = "".join(dict.fromkeys(c for c in x if c in y))
    seen = "".join(c for c in y if c in x)
    if len(first) != 5 or len(seen) != 5 or seen != "[AMEz":
        raise ValueError("Unexpected alignment")
    ranks = {seen.translate(str.maketrans(first, first[i:] + first[:i])): i for i in range(5)}
    slots = [j for j, c in enumerate(y) if c in x]

    def common(order):
        text = list(y)
        for pos, sign in zip(slots, order, strict=True):
            text[pos] = sign
        return tuple(len(set(zip(x, x[d:])) & set(zip(text, text[d:]))) for d in (1, 2))

    sizes = {"".join(s): common(s) for s in permutations(seen)}
    return seen, ranks, sizes


def complete(path):
    table = defaultdict(lambda: defaultdict(list))
    for r in read(path):
        rows = table[r["capacity"]][r["order"]]
        if int(r["block"]) != len(rows):
            raise ValueError("Inconsistent ordering sample")
        rows.append({k: float(v) for k, v in r.items() if k not in ("capacity", "block", "order")})
    if table.keys() != errors.keys():
        raise ValueError("Missing inventory")
    return table


def ranking(values):
    return {s: k for k, s in enumerate(sorted(values, key=lambda s: -math.fsum(values[s])), 1)}


def scale(f, u):
    return [a * u for a in f]


def weights(rows, name):
    return [r["proposal"] * r[name] for r in rows]


def fraction(w, key, total):
    n = weights(w, key)
    return ratio(n, total) if any(total) else ("", "")


def totals(w, field):
    if field == "full":
        return weights(w, "total")
    if field == "positive":
        return weights(w, "positive")
    keep = []
    for row in w:
        both = row["both_of"]
        x, y = row["x_of"], row["y_of"]
        total = row["total"]
        if not 0 <= both <= min(x, y) * (1 + 1.0e-10) or x + y - both > total * (1 + 1.0e-10):
            raise ValueError("Inconsistent opening masses")
        selected = {"no_of": x + y - both, "no_x": x, "no_y": y}
        if field not in selected:
            raise ValueError("Unknown conditioning")
        keep.append(row["proposal"] * max(0, total - selected[field]))
    return keep


def comparisons(model, c, rows, real, rotations, sizes):
    for kind in ("full", "positive", "no_of", "no_x", "no_y"):
        scores = {s: totals(v, kind) for s, v in rows.items()}
        ranks = ranking(scores)
        half = len(scores[real]) // 2
        split = [ranking({s: v[lo : lo + half] for s, v in scores.items()}) for lo in (0, half)]
        normalized = [mean(v) for v in zip(*scores.values(), strict=True)]
        actual = scores[real]
        for s in sorted(scores, key=ranks.get):
            a = scores[s]
            gain, se = ratio(a, normalized)
            comp, sd = ratio(a, actual)
            yield (
                model,
                c,
                kind,
                s,
                rotations.get(s, ""),
                *sizes[s],
                ranks[s],
                *(v[s] for v in split),
                gain,
                se,
                comp,
                sd,
                max(a) / sum(a),
            )


features = (
    "x_fh",
    "x_fth",
    "y_fh",
    "y_fth",
    "x_of",
    "y_of",
    "both_of",
    "x_on",
    "y_on",
    "both_on",
    "x_in",
    "y_in",
    "both_in",
)
questions = (
    ("x_fth", "x_fh"),
    ("x_of", "x_fh"),
    ("y_fth", "y_fh"),
    ("y_of", "y_fh"),
    ("of_fth", "x_of"),
    ("of_fthe", "x_of"),
    ("both_of", "x_of"),
    ("both_of", "y_of"),
)


def probabilities(model, c, rows, real, rotations, sizes):
    ref = rows[real]
    y = [r["y"] for r in ref]
    for field in ("fh", "fth", "of", "on", "in"):
        v = [r["y"] * r["base_" + field] for r in ref]
        yield (
            model,
            c,
            "",
            "base_" + field,
            "y",
            *ratio(v, y),
            sum(x > 0 for x in v),
            max(v) / sum(v) if any(v) else "",
        )
    ranks = ranking({s: weights(v, "total") for s, v in rows.items()})
    for s in sorted(rows, key=ranks.get):
        if ranks[s] > 10 and s not in rotations and sizes[s] != (1, 1):
            continue
        batch = rows[s]
        for key, den in [(k, "total") for k in features] + list(questions):
            n = weights(batch, key)
            d = weights(batch, den)
            if not any(d):
                continue
            if any(a > b * (1 + 1.0e-10) for a, b in zip(n, d, strict=True)):
                raise ValueError("Conditional outside its support")
            yield (model, c, s, key, den, *ratio(n, d), sum(x > 0 for x in n), max(n) / sum(n) if any(n) else "")


def agreements(model, c, rows, real, rotations, logs, base, fit, selected):
    m = 57 if c == "z408" else 68
    correction = math.perm(m, 8) / math.perm(m - 29, 3)
    for s, j in sorted(rotations.items(), key=lambda item: item[1]):
        batch = rows[s]
        truth = weights(batch, "total")
        y = [r["y"] for r in batch]
        x = batch[0]["x"]
        mass = mean(truth) * x
        err = uncertainty(truth) * x
        earlier, rse, _ = logs[c, 0, j]
        direct = math.exp(earlier)
        z = standardize(mass, direct, err, rse * direct)
        current, se = ratio(scale(truth, correction), y)
        comparison = []
        if s == real:
            k = (model + "-reset", c, errors[c])
            data = fit[k]
            for v, u, q, qse in [(current, se, float(data["factor"]), float(data["se"]))] + [
                (*fraction(batch, "x_" + name, truth), *selected[*k, prefix])
                for name, prefix in zip(("of", "on", "in"), ("OFTHE", "ONTHE", "INTHE"), strict=True)
            ]:
                comparison.extend((v, u, q, qse, standardize(v, q, u, qse)))
        else:
            comparison = [""] * 20
        yield (model, c, s, j, abs(x / base - 1), math.log(mass), err / mass, earlier, rse, z, *comparison)


def summarize(build, d, model, groups=96):
    real, rotations, sizes = structure(d.parents[2] / "data" / "raw")
    _, logs = distribution(d / f"transfer-{model}.tsv")
    restricted = sparse(d, model, "reset")
    fit = {(r["language"], r["capacity"], r["error"]): r for r in read(d / "unrestricted.tsv")}
    selected = {
        (r["language"], r["capacity"], r["error"], r["set"]): (float(r["posterior"]), float(r["posterior_se"]))
        for r in read(d / "retention.tsv")
    }
    tables = complete(build / "orderings" / f"{model}.tsv")
    scores = []
    phrases = []
    checks = []
    for c, table in tables.items():
        if (
            groups < 4
            or groups % 2
            or table.keys() != sizes.keys()
            or any(len(v) != groups for v in table.values())
        ):
            raise ValueError("Incomplete orderings")
        for block in zip(*table.values(), strict=True):
            if not math.isclose(mean(r["positive"] for r in block), 1, abs_tol=1.0e-10):
                raise ValueError("Mixture does not integrate")
            if any(r["total"] > r["positive"] * (1 + 1.0e-10) for r in block):
                raise ValueError("Unbounded availability adjustment")
            if len({(r["proposal"], r["x"], r["y"]) for r in block}) != 1:
                raise ValueError("Mismatched blocks")
        base = float(restricted[c, errors[c]]["8/8"]["mass"])
        scores.extend(comparisons(model, c, table, real, rotations, sizes))
        phrases.extend(probabilities(model, c, table, real, rotations, sizes))
        checks.extend(agreements(model, c, table, real, rotations, logs, base, fit, selected))
    return scores, phrases, checks


def analyze(build, d, groups, suffix=""):
    scores = [
        (
            "model",
            "inventory",
            "condition",
            "order",
            "rotation",
            "gap1",
            "gap2",
            "rank",
            "first",
            "second",
            "gain",
            "se",
            "vs_real",
            "vs_real_se",
            "peak",
        )
    ]
    phrases = [("model", "inventory", "order", "feature", "given", "p", "se", "groups_positive", "peak")]
    checks = [
        (
            "model",
            "inventory",
            "order",
            "rotation",
            "relative_gap",
            "log_joint",
            "rse",
            "direct",
            "direct_rse",
            "z",
            *(
                f"{p}_{k}"
                for p in ("factor", "of", "on", "in")
                for k in ("value", "se", "previous", "previous_se", "z")
            ),
        )
    ]
    for model in models:
        a, b, c = summarize(build, d, model, groups)
        scores.extend(a)
        phrases.extend(b)
        checks.extend(c)
    for label, table in (("orderings", scores), ("common", phrases), ("agreement", checks)):
        rows = [(*table[0], "groups"), *((*row, groups) for row in table[1:])]
        write(d / f"{label}{suffix}.tsv", rows)


if __name__ == "__main__":
    analyze(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), sys.argv[4] if len(sys.argv) > 4 else "")
