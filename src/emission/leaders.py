import sys
from collections import defaultdict
from itertools import groupby
from math import fsum, hypot, isclose
from pathlib import Path

from ablation import conditions
from compare import ratio
from priors import schedules, sparse
from report import read, write


def key(r):
    return r["capacity"], r["error"]


def check_mass(actual, expected):
    if not isclose(actual, expected, rel_tol=2e-9, abs_tol=1e-15):
        raise ValueError(f"Inconsistent probability {actual} versus {expected}")


def normalized(p, se, fit):
    total = float(fit["factor"])
    posterior = p / total
    return posterior, hypot(se, posterior * float(fit["se"])) / total


def leaders(path):
    selections = {}
    cumulative = 0.0
    mass = 0.0
    for j, r in enumerate(read(path), 1):
        text = r["text"]
        if int(r["rank"]) != j or text in selections:
            raise ValueError("Duplicate text or missing rank")
        p = float(r["probability"])
        total = float(r["mass"]) / p
        if j == 1:
            mass = total
        check_mass(total, mass)
        selections[text] = (j, p)
        cumulative += p
        check_mass(cumulative, float(r["cumulative"]))
    if len(selections) != 32768:
        raise ValueError("Incomplete short selection")
    return selections, cumulative, mass


def shortlist(build, folder, label):
    selections, cumulative, mass = leaders(build / "leaders" / f"{label}.tsv")
    gap = max(
        abs(mass / float(profile["8/8"]["mass"]) - 1) for profile in sparse(folder, *label.split("-")).values()
    )
    if gap > 1.0e-8:
        raise ValueError("Inconsistent short totals")
    return selections, cumulative, gap


def positions(rows, column):
    order = sorted(rows, key=lambda r: (-float(r[column]), r["text"]))
    return {r["text"]: j for j, r in enumerate(order, 1)}


def batches(folder, label):
    grouped = defaultdict(lambda: defaultdict(list))
    for r in read(folder / f"selected-{label}.tsv"):
        samples = grouped[key(r)][r["set"]]
        if int(r["block"]) != len(samples):
            raise ValueError("Incomplete block sequence")
        samples.append(r)
    if grouped.keys() != schedules.keys():
        raise ValueError("Incomplete sign inventories")
    return grouped


def summarize(build, folder, label, fit):
    selections, cumulative, gap = shortlist(build, folder, label)
    prefixes = list(read(folder / f"openings-{label}.tsv"))
    opening = {r["prefix"]: float(r["probability"]) for r in prefixes}
    choice = {"OFTHE", "INTHE", "ONTHE"} | {r["prefix"] for r in prefixes[:3]}
    groups = batches(folder, label)
    complete = set()
    info = []
    ranks = []
    for index, lines in groupby(read(build / "selected" / f"{label}.tsv"), key):
        data = list(lines)
        texts = {r["text"] for r in data}
        if index in complete or len(texts) != len(data) or not selections.keys() <= texts:
            raise ValueError("Invalid selection")
        complete.add(index)
        result = fit[label, *index]
        samples = groups[index]
        if samples.keys() != choice | {"union", "leaders"}:
            raise ValueError("Missing groups")
        sets = {"union": data, "leaders": [], **{name: [] for name in choice}}
        for r in data:
            x = r["text"]
            rank = int(r["rank"])
            if rank:
                expected, p = selections[x]
                if rank != expected:
                    raise ValueError("Inconsistent rank for selected text")
                check_mass(float(r["prior"]), p)
                sets["leaders"].append(r)
            if x[:5] in choice:
                sets[x[:5]].append(r)
            elif not rank:
                raise ValueError("Candidate outside requested union")
        for name, rows in sets.items():
            blocks = samples[name]
            if len(blocks) != 96 or any(len(rows) != int(b["count"]) for b in blocks):
                raise ValueError("Incomplete ranking samples")
            prior = fsum(float(r["prior"]) for r in rows)
            check_mass(prior, float(blocks[0]["prior"]))
            if name == "leaders":
                check_mass(prior, cumulative)
                if len(rows) != 32768:
                    raise ValueError("Missing leader")
            if name in choice:
                if len(rows) != 7980:
                    raise ValueError("Missing prefix completions")
                if name in opening:
                    check_mass(prior, opening[name])
            factor, se = ratio([float(b["joint"]) for b in blocks], [float(b["y"]) for b in blocks])
            check_mass(prior * factor, fsum(float(r["scaled"]) for r in rows))
            prob, err = normalized(factor, se, result)
            info.append(
                (label, *index, name, len(rows), gap, prior, factor, se, prob, err, prob * prior, err * prior)
            )
        ranks_all = [positions(data, column) for column in ("scaled", "first", "second")]
        for r in data:
            x = r["text"]
            rank = int(r["rank"])
            places = [q[x] for q in ranks_all]
            if 1 <= rank <= 50 or min(places) <= 50 or x == "OFTHEDERECTOR":
                post, se = normalized(float(r["scaled"]), float(r["se"]), result)
                prior = float(r["prior"])
                ranks.append(
                    (
                        label,
                        *index,
                        x,
                        rank,
                        *places,
                        prior,
                        post,
                        se,
                        post / prior,
                        int(r["hits"]),
                        float(r["largest"]),
                    )
                )
    if complete != schedules.keys():
        raise ValueError("Missing sign conditions")
    return info, ranks


def evaluate(build, folder):
    fit = {(r["language"], *key(r)): r for r in read(folder / "unrestricted.tsv")}
    totals = [
        (
            "language",
            "capacity",
            "error",
            "set",
            "count",
            "relative_gap",
            "prior",
            "factor",
            "se",
            "gain",
            "gain_se",
            "posterior",
            "posterior_se",
        )
    ]
    ranks = [
        (
            "language",
            "capacity",
            "error",
            "reading",
            "short_rank",
            "rank",
            "first_rank",
            "second_rank",
            "prior",
            "posterior",
            "se",
            "gain",
            "blocks_positive",
            "largest_share",
        )
    ]
    for label in conditions:
        a, b = summarize(build, folder, label, fit)
        totals.extend(a)
        ranks.extend(sorted(b, key=lambda t: (t[1], t[2], t[5])))
    write(folder / "retention.tsv", totals)
    write(folder / "ranked.tsv", ranks)


if __name__ == "__main__":
    evaluate(Path(sys.argv[1]), Path(sys.argv[2]))
