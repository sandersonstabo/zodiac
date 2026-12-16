from collections import defaultdict
import math
from pathlib import Path
import statistics
import sys

from compare import ratio
from report import read, write


def insertion(directory, names):
    yield ("reference", "capacity", "route", "groups", "log_joint", "se", "largest", "leave_low", "leave_high",
           "factor", "factor_se", "against_printed", "contrast_se", "old_log_joint", "old_z", "direct_log_joint", "direct_z")
    old = {(r["reference"], r["capacity"], r["route"]): r for r in read(directory / "merged.tsv")
           if r["schedule"] == "page" or (r["route"], r["capacity"], r["schedule"]) == ("printed", "z408", "language")}
    direct = {(r["corpus"], r["capacity"], r["reading"]): r for r in read(directory / "summary.tsv")
              if r["schedule"] == "page"}
    for name in names:
        groups = defaultdict(list)
        for r in read(directory / f"insertion-{name}.tsv"):
            groups[name, r["capacity"], r["reading"]].append(r)
        estimates = {}
        for key, records in groups.items():
            if len({r["group"] for r in records}) != 128 or len(records) != 128 or len(groups) != 10:
                raise ValueError(f"Incomplete insertion test in {key}")
            m = {"z408": 57, "z340": 68}[key[1]]
            full = [float(r["exact"]) for r in records]
            weight = [float(r["x"]) * float(r["y"]) for r in records]
            n = len(full)
            scale = math.log(math.perm(m - 29, 3) / math.perm(m, 8))
            joint = math.log(statistics.mean(full)) + scale
            se = statistics.stdev(full) / math.sqrt(n) / statistics.mean(full)
            estimates[key] = joint, se
            x, y = estimates[key[0], key[1], "printed"]
            joint_old = float(old[key]["log_joint"])
            joint_direct = float(direct[key]["log_joint"])
            yield (*key, n, joint, se, max(full) / sum(full),
                   math.log((sum(full) - max(full)) / (n - 1)) + scale,
                   math.log((sum(full) - min(full)) / (n - 1)) + scale,
                   *ratio(full, weight), joint - x, math.hypot(se, y) if key[2] != "printed" else 0,
                   joint_old, (joint - joint_old) / math.hypot(se, float(old[key]["log_relative_se"])),
                   joint_direct, (joint - joint_direct) / math.hypot(se, float(direct[key]["relative_se"])))


def scores(histogram):
    first = sum(x for (i, j), x in histogram.items() if i == 0)
    last = sum(x for (i, j), x in histogram.items() if j == 0)
    both = histogram[0, 0]
    out = {"NOT": first, "MAN": last, "NOT_MAN": both, "MAN_given_NOT": both / first}
    for d in (1, 2):
        out[f"through_{d}"] = sum(x for (i, j), x in histogram.items() if i + j <= d)
    for err in (0.02, 0.05, 0.10):
        out[f"noise_{err:.2f}"] = sum(x * (err / 25) ** (i + j) * (1 - err) ** (6 - i - j)
                                     for (i, j), x in histogram.items())
    return out


def anchors(directory, names, modes=("reset", "cue")):
    yield ("reference", "context", "capacity", "error", "feature", "prior", "posterior", "ratio")
    for name in names:
        control = {(r["capacity"], r["error"], r["value"]): float(r["probability"])
                   for r in read(directory / f"short-{name}.tsv") if r["feature"] in ("cipher", "phrase")}
        for context in modes:
            groups = defaultdict(dict)
            for row in read(directory / f"anchors-{name}-{context}.tsv"):
                key = row["capacity"], row["error"]
                groups[key][int(row["first"]), int(row["last"])] = float(row["probability"])
                if context == "reset" and key[0] != "language":
                    assert math.isclose(control[*key, "Z13"], float(row["mass"]), rel_tol=1e-10)
            if len(groups) != 6 or any(len(h) != 16 for h in groups.values()):
                raise ValueError(f"Incomplete anchor grid in {name}-{context}")
            prior = scores(groups.pop(("language", "0")))
            for key, table in groups.items():
                for feature, post in scores(table).items():
                    if context == "reset" and (*key, feature) in control:
                        assert math.isclose(control[*key, feature], post, rel_tol=1e-10)
                    yield name, context, *key, feature, prior[feature], post, post / prior[feature]


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    if sys.argv[2] == "insertion":
        write(folder / "inserted.tsv", insertion(folder, ("books5", "brown5")))
    elif sys.argv[2] == "anchors":
        write(folder / "anchored.tsv", anchors(folder, ("brown3", "books3", "brown4", "brown5", "books5")))
    elif sys.argv[2] == "word":
        write(folder / "word-anchored.tsv", anchors(folder, ("brown5", "books5"), ("start", "after")))
    elif sys.argv[2] == "direct":
        from report import summary
        write(folder / "direct.tsv", summary(folder, ("direct-brown5", "direct-books5")))
    else:
        raise ValueError("Expected insertion, direct, anchors or word")
