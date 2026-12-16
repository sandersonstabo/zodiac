import math
import string
import sys
from collections import defaultdict
from pathlib import Path

from compare import ratio
from priors import models, schedules, sparse, standardize
from report import read, write

conditions = [f"{m}-reset" for m in models] + ["brown5-after", "books5-after"]
choices = ["AIMGOTONORMAN", "ALMYOTONORMAN"]
observations = ["early", "late", "both", "repairs"]


def grouped(file, n, counter):
    groups = defaultdict(list)
    for r in read(file):
        batch = groups[r["capacity"], r["error"]]
        if counter and int(r[counter]) != len(batch):
            raise ValueError(f"Group mismatch at {file}")
        batch.append(r)
    if groups.keys() != schedules.keys() or any(len(v) != n for v in groups.values()):
        raise ValueError(f"Incomplete results in {file}")
    return groups


def estimate(batch, top, bottom):
    return ratio([top(r) for r in batch], [bottom(r) for r in batch])


def factor(batch, name="joint"):
    return estimate(batch, lambda r: float(r[name]), lambda r: float(r["y"]))


def weighted(batch, name, den="", weight="joint"):
    return estimate(
        batch,
        lambda r: float(r[name]) * float(r[weight]),
        lambda r: (float(r[den]) if den else 1) * float(r[weight]),
    )


def ranking(detail, folders, fits):
    rows = []
    leaders = []
    gaps = []
    for condition in conditions:
        model, ctx = condition.split("-")
        reference = sparse(folders, model, ctx)
        corrections = {}
        for scope in observations:
            suffix = condition if scope == "repairs" else f"{scope}-{condition}"
            data = grouped(detail / f"{suffix}.tsv", 15960, None)
            samples = grouped(folders / f"{scope}-{condition}.tsv", 96 if scope == "repairs" else 64, "group")
            for key, population in data.items():
                common = condition, *key, scope
                batch = samples[key]
                table = reference[key]["8/8"]
                raw = float(batch[0]["class_mass"])
                if not math.isclose(raw, float(table["mass"]) * float(table["distance1"]), rel_tol=2e-10):
                    raise ValueError("Repair prior disagrees with independent marginal")
                for label in ("prior", "posterior", "first", "second"):
                    if not math.isclose(math.fsum(float(r[label]) for r in population), 1.0, rel_tol=2e-10):
                        raise ValueError(f"Unnormalized {label} for {common}")
                if len({r["links"] for r in population}) != len(population):
                    raise ValueError("Duplicate stencil")

                def event(k, predicate, population=population):
                    return sum(float(r[k]) for r in population if predicate(r))

                def near(r):
                    return r["links"].startswith("RAN")

                front, front_se = weighted(batch, "front")
                if abs(front - event("posterior", lambda r: r["text"][3] != "N")) > 1.0e-10:
                    raise ValueError("Inconsistent site weights")
                if scope != "repairs" and abs(weighted(batch, "ran")[0] - event("posterior", near)) > 1.0e-10:
                    raise ValueError("Inconsistent early weights")
                p, se = factor(batch)
                double_check = correction_se = gap_z = ""
                if scope == "both":
                    corrections[key] = estimate(
                        batch, lambda r: float(r["joint"]) * float(r["corrected"]), lambda r: float(r["y"])
                    )
                    for token, target in zip(("IG", "LY"), choices, strict=True):
                        weights = [float(r["joint"]) for r in batch]
                        pieces = {
                            a: [float(r[f"{token}_{a}"]) * w for r, w in zip(batch, weights, strict=True)]
                            for a in string.ascii_uppercase
                        }
                        total = [sum(col) for col in zip(*pieces.values(), strict=True)]
                        den = [float(r["corrected"]) * w for r, w in zip(batch, weights, strict=True)]
                        for letter, values in pieces.items():
                            gaps.append(
                                (condition, *key, target, letter, *ratio(values, total), *ratio(total, den))
                            )
                if scope == "repairs":
                    double_check, correction_se = corrections[key]
                    gap_z = standardize(p, double_check, se, correction_se)
                ranks = {}
                for label in ("prior", "posterior", "first", "second"):
                    order = sorted(population, key=lambda r: -float(r[label]))
                    ranks[label] = {r["text"]: i for i, r in enumerate(order, 1)}
                prior = min(population, key=lambda r: ranks["prior"][r["text"]])
                best = min(population, key=lambda r: ranks["posterior"][r["text"]])
                current = {r["text"]: r for r in population}
                for r in population:
                    name = r["text"]
                    if min(rank[name] for rank in ranks.values()) <= 10 or name in choices:
                        leaders.append(
                            (
                                *common,
                                name,
                                r["links"],
                                *(rank[name] for rank in ranks.values()),
                                *(float(r[k]) for k in ("prior", "posterior", "se", "first", "second")),
                                int(r["hits"]),
                                float(r["largest"]),
                            )
                        )
                full_p, full_se = fits[condition, *key]
                class_prior = float(table["distance1"])
                posterior = class_prior * p / full_p
                full_stats = (
                    (full_p, full_se, class_prior, posterior, posterior * math.hypot(se / p, full_se / full_p))
                    if scope == "repairs"
                    else ("", "", class_prior, "", "")
                )
                rows.append(
                    (
                        *common,
                        len(batch),
                        p,
                        se,
                        double_check,
                        correction_se,
                        gap_z,
                        float(batch[0]["front_prior"]),
                        front,
                        front_se,
                        event("prior", near),
                        event("posterior", near),
                        prior["text"],
                        float(prior["prior"]),
                        best["text"],
                        float(best["posterior"]),
                        float(best["se"]),
                        *(float(current[name][k]) for name in choices for k in ("prior", "posterior", "se")),
                        *full_stats,
                    )
                )
    left = ("language", "capacity", "error")
    write(
        folders / "decomposition.tsv",
        [
            (
                *left,
                "scope",
                "groups",
                "factor",
                "se",
                "reweighted",
                "reweighted_se",
                "gap_z",
                "front_prior",
                "front",
                "front_se",
                "RAN_prior",
                "RAN",
                "prior_leader",
                "prior_best",
                "leader",
                "best",
                "best_se",
                "IG_prior",
                "IG",
                "IG_se",
                "LY_prior",
                "LY",
                "LY_se",
                "all_factor",
                "all_se",
                "class_prior",
                "class_posterior",
                "class_se",
            ),
            *rows,
        ],
    )
    write(
        folders / "candidates.tsv",
        [
            (
                *left,
                "scope",
                "reading",
                "links",
                "prior_rank",
                "rank",
                "first_rank",
                "second_rank",
                "prior",
                "posterior",
                "se",
                "first",
                "second",
                "blocks_positive",
                "largest_share",
            ),
            *sorted(leaders),
        ],
    )
    write(folders / "gap.tsv", [(*left, "reading", "letter", "mass", "se", "reading_mass", "reading_se"), *gaps])


def extension(detail, folders):
    direct = {
        (r["reference"], r["capacity"], r["error"]): r
        for r in read(folders / "joint.tsv")
        if r["method"] == "direct" and r["q"] == "8/8"
    }
    entries = []
    fits = {}
    top = []
    for condition in conditions:
        model, ctx = condition.split("-")
        reference = sparse(folders, model, ctx)
        data = grouped(folders / f"extension-{condition}.tsv", 96, "block")
        rankings = grouped(detail / f"{condition}.tsv", 16900, None)
        for key, batch in data.items():
            base = reference[key]["8/8"]
            exact = float(base["mass"])
            relative = max(abs(float(r["x"]) / exact - 1) for r in batch)
            if relative > 5.0e-10:
                raise ValueError("Incompatible X mass")
            new = factor(batch)
            fits[condition, *key] = new
            previous = [""] * 4
            if ctx == "reset":
                old = direct[model, *key]
                previous = [float(old["factor"]), float(old["se"]), float(old["xy"]), float(old["yx"])]
            groups = defaultdict(list)
            for r in rankings[key]:
                groups[r["feature"]].append(r)
            for feature, n in [("early", 15600), ("suffix", 650), ("late", 650)]:
                candidates = groups[feature]
                if len({r["value"] for r in candidates}) != n:
                    raise ValueError("Missing projection")
                for k in ("prior", "posterior", "first", "second"):
                    if abs(sum(float(r[k]) for r in candidates) - 1) > 1.0e-9:
                        raise ValueError("Projection not normalized")
                order = sorted(candidates, key=lambda r: -float(r["posterior"]))
                before = sorted(candidates, key=lambda r: -float(r["prior"]))
                if feature == "suffix" and (
                    before[0]["value"] != base["am"]
                    or abs(float(before[0]["prior"]) - float(base["peak"])) > 1.0e-10
                ):
                    raise ValueError("Suffix probabilities disagree")
                rank = {r["value"]: i for i, r in enumerate(before, 1)}
                for j, r in enumerate(order, 1):
                    code = r["value"]
                    if j <= 10 or rank[code] <= 10 or code in ("RAN", "IG", "LY"):
                        top.append(
                            (
                                condition,
                                *key,
                                feature,
                                code,
                                rank[code],
                                j,
                                *(float(r[k]) for k in ("prior", "posterior", "se", "first", "second")),
                                int(r["hits"]),
                            )
                        )
            entries.append(
                (
                    condition,
                    *key,
                    relative,
                    *factor(batch, "positive"),
                    *new,
                    *previous,
                    *weighted(batch, "ran"),
                    *weighted(batch, "ig"),
                    *weighted(batch, "ing", "ig"),
                    *weighted(batch, "ly"),
                    *weighted(batch, "lly", "ly"),
                )
            )
    write(
        folders / "unrestricted.tsv",
        [
            (
                "language",
                "capacity",
                "error",
                "relative_gap",
                "positive",
                "positive_se",
                "factor",
                "se",
                "direct",
                "direct_se",
                "xy",
                "yx",
                "RAN",
                "RAN_se",
                "IG",
                "IG_se",
                "N_given_IG",
                "N_se",
                "LY",
                "LY_se",
                "L_given_LY",
                "L_se",
            ),
            *entries,
        ],
    )
    write(
        folders / "projections.tsv",
        [
            (
                "language",
                "capacity",
                "error",
                "feature",
                "letters",
                "prior_rank",
                "rank",
                "prior",
                "posterior",
                "se",
                "first",
                "second",
                "blocks_positive",
            ),
            *top,
        ],
    )
    return fits


if __name__ == "__main__":
    build = Path(sys.argv[1])
    directory = Path(sys.argv[2])
    estimates = extension(build / "extensions", directory)
    ranking(build / "stencils", directory, estimates)
