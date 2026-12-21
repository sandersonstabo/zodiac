import math
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

from priors import models
from report import read, write

variants = {
    "printed": ("short", "123"),
    "short132": ("short", "132"),
    "short312": ("short", "312"),
    "adjacent": ("adjacent", "213"),
    "distant": ("distant", "321"),
    "across": ("across", "21"),
}
shared_end = {"short132": 1, "short312": 32, "adjacent": 1}
fields = ("mean", "se", "first", "second", "peak")


@dataclass(frozen=True)
class Sample:
    mean: float
    se: float
    first: float
    second: float
    peak: float

    def discrepancy(self):
        return abs(self.first - self.second) / (2 * self.se) if self.se else 0.0


def same(u, v):
    if not math.isclose(u, v, rel_tol=1e-10, abs_tol=1e-12):
        raise ArithmeticError((u, v))


def union_bound(parts, denominator=None):
    q = math.fsum(s.mean for s in parts)
    spread = math.fsum(s.se for s in parts)
    if denominator is None:
        return q, spread
    if denominator.mean <= 0:
        return "", ""
    ratio = q / denominator.mean
    return ratio, (spread + ratio * denominator.se) / denominator.mean


def supersets(exact):
    result = list(exact)
    if not result or len(result) & (len(result) - 1):
        raise ValueError("Invalid number of masks")
    step = 1
    while step < len(result):
        for j in range(len(result)):
            if not j & step:
                result[j] += result[j | step]
        step *= 2
    return result


def collapse(group, variant):
    log = group["log", "joint", 0, 0]
    exact = [group["exact", str(i), 0, 0] for i in range(64)]
    sub = [group["include", str(i), 0, 0] for i in range(64)]
    longest = [group["longest", str(i), 0, 0] for i in range(14)]
    phrase = [group["phrase", str(i), 1, 26] for i in range(4)]
    words = {s: v for (k, s, _, _), v in group.items() if k == "word"}
    runs = {(int(s), x, y): v for (k, s, x, y), v in group.items() if k == "run"}
    if len(runs) != sum((14 - n) * (33 - n) for n in range(2, 14)):
        raise ValueError("Incomplete alignments")
    if len(group) != 1 + 128 + 14 + 4 + len(runs) + len(words):
        raise ValueError("Unexpected event class")
    for (n, x, y), r in runs.items():
        if x < 1 or x + n > 14 or y < 1 or y + n > 33 or not 2 <= n <= 13:
            raise ValueError("Invalid placement")
        if n > 2 and r.mean > min(runs[n - 1, x, y].mean, runs[n - 1, x + 1, y + 1].mean) + 1e-12:
            raise ArithmeticError("An extension exceeds a prefix or suffix")
    end = runs[4, 10, 7]
    for field in ("mean", "first", "second"):

        def val(e, field=field):
            return getattr(e, field)

        total = supersets(list(map(val, exact)))
        same(sum(map(val, longest)), 1)
        same(sum(map(val, longest[:2])), 0)
        same(total[0], 1)
        same(total[33], 0)
        for target, row in zip(total, sub, strict=True):
            same(target, val(row))
        same(val(runs[3, 2, 27]), total[2])
        same(val(runs[5, 1, 26]), total[14])
        same(val(runs[6, 1, 26]), total[30])
        same(sum(map(val, phrase)), total[14])
        same(val(runs[2, 12, 9]), 1)
        if variant == "printed":
            same(val(end), 0)
        if variant in shared_end:
            offset = shared_end[variant]
            same(val(end), total[offset])
            same(val(phrase[2]) + val(phrase[3]), total[offset | 14])
        if sum(map(val, words.values())) > val(end) + 1e-11:
            raise ArithmeticError("Word total exceeds overlap")
    return log, sub, longest, phrase, words, runs


def parse(path):
    data = defaultdict(dict)
    seeds = {}
    for row in read(path):
        model, variant = row["inventory"], row["variant"]
        key = model, variant
        if seeds.setdefault(key, row["seed"]) != row["seed"]:
            raise ValueError("Mismatched random stream")
        event = row["event"], row["value"], int(row["x"]), int(row["y"])
        if event in data[key]:
            raise ValueError("Repeated record")
        values = [float(row[c]) for c in fields]
        if not all(map(math.isfinite, values)):
            raise ValueError("Nonfinite result")
        item = Sample(*values)
        if item.se < 0 or not 0 <= item.peak <= 1 + 1e-10:
            raise ValueError("Invalid uncertainty")
        if event[0] != "log" and any(not 0 <= v <= 1 + 1e-10 for v in values):
            raise ValueError("Invalid probability")
        data[key][event] = item
    if set(data) != {(m, v) for m in ("z408", "z340") for v in variants} or len(set(seeds.values())) != len(data):
        raise ValueError("Invalid set of samples")
    for key, group in data.items():
        yield *key, seeds[key], collapse(group, key[-1])


def check_against(directory, model):
    return {(r["inventory"], r["test"], r["order"]): r for r in read(directory / f"neighbor-target-{model}.tsv")}


def summarize(directory):
    summary = [
        (
            "model",
            "inventory",
            "variant",
            "at_least_3",
            "se3",
            "at_least_4",
            "bound4",
            "at_least_5",
            "bound5",
            "at_least_6",
            "bound6",
            "five",
            "se5",
            "ofthe_and_five",
            "bound_of",
            "ofthe_if_five",
            "bound_if",
            "end",
            "se_end",
            "both",
            "bound_both",
            "both_ofthe",
            "se_both_of",
            "five_if_end",
            "bound_five_if_end",
            "top_end",
            "top_end_p",
            "listed",
            "nonzero_max",
        )
    ]
    effects = [
        (
            "model",
            "inventory",
            "variant",
            "event",
            "value",
            "x",
            "y",
            "mean",
            "se",
            "first",
            "second",
            "peak",
            "half_z",
        )
    ]
    comparisons = [
        (
            "model",
            "inventory",
            "variant",
            "log",
            "se",
            "peak",
            "half_z",
            "previous",
            "prior_se",
            "difference_z",
            "max_half_z",
            "max_peak",
        )
    ]
    placements = [
        ("model", "inventory", "variant", "length", "rank", "x", "y", "mean", "se", "first", "second", "peak")
    ]
    for model in models:
        alternate = check_against(directory, model)
        for inventory, variant, seed, (log, sub, longest, phrase, words, runs) in parse(
            directory / f"runs-{model}.tsv"
        ):
            key = model, inventory, variant
            previous = alternate[inventory, *variants[variant]]
            other, se = float(previous["log"]), float(previous["rse"])
            if previous["seed"] == seed:
                raise ArithmeticError("Overlapping streams")
            delta = (log.mean - other) / math.hypot(log.se, se)
            focus = [sub[i] for i in (1, 2, 4, 8, 14, 16, 30, 32)]
            comparisons.append(
                (
                    *key,
                    log.mean,
                    log.se,
                    log.peak,
                    log.discrepancy(),
                    other,
                    se,
                    delta,
                    max(x.discrepancy() for x in focus),
                    max(x.peak for x in focus),
                )
            )
            end = runs[4, 10, 7]
            five = sub[14]
            word = max(words, key=lambda w: words[w].mean, default=None)
            top = words[word].mean if word else 0
            listed = math.fsum(v.mean for v in words.values())
            high = max(i for i, x in enumerate(longest) if x.mean > 0)
            summary.append(
                (
                    *key,
                    1 - longest[2].mean,
                    longest[2].se,
                    *union_bound(longest[4:]),
                    *union_bound(longest[5:]),
                    *union_bound(longest[6:]),
                    five.mean,
                    five.se,
                    *union_bound(phrase[1::2]),
                    *union_bound(phrase[1::2], five),
                    end.mean,
                    end.se,
                    *union_bound(phrase[2:]),
                    phrase[3].mean,
                    phrase[3].se,
                    *union_bound(phrase[2:], end),
                    word or "-",
                    top,
                    listed,
                    high,
                )
            )

            def save(event, value, x, y, sample, key=key):
                effects.append(
                    (*key, event, value, x, y, *(getattr(sample, c) for c in fields), sample.discrepancy())
                )

            for i in (1, 2, 4, 8, 16, 32, 6, 10, 12, 14, 15, 30, 46):
                save("include", i, 0, 0, sub[i])
            save("run", 4, 10, 7, end)
            for i, v in enumerate(phrase):
                save("phrase", i, 1, 26, v)
            for i in range(2, 8):
                ordered = sorted(
                    ((k, v) for k, v in runs.items() if k[0] == i and v.mean > 0), key=lambda a: (-a[1].mean, a[0])
                )
                for rank, ((n, x, y), v) in enumerate(ordered[:3], 1):
                    placements.append((*key, n, rank, x, y, *(getattr(v, c) for c in fields)))
    for name, rows in zip(
        ("summary", "links", "check", "placements"), (summary, effects, comparisons, placements), strict=True
    ):
        write(directory / f"runs-{name}.tsv", rows)


if __name__ == "__main__":
    summarize(Path(sys.argv[1]))
