import math
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path

from compare import ratio
from priors import models, schedules, nodes, sparse
from report import read, uncertainty, write


def compare_windows(directory):
    yield ("reference", "message", "inventory", "mode", "n", "unique_patterns", "distinct8", "shape13",
           "strictly_one", "favors_one", "uncertain", "median_ratio", "largest_ratio", "at_least_target",
           "target_ratio", "p90_relative_error", "target_z_one", "target_z_full")
    for name in models:
        reference = sparse(directory, name, "reset")
        data = list(read(directory / f"blind-{name}.tsv"))
        target, *windows = data
        if target["source"] != "z13" or target["mode"] != "target" or len(windows) != 1412:
            raise ValueError("Missing solved controls")
        groups = defaultdict(list)
        plain = {}
        for w in windows:
            groups[w["source"], w["mode"]].append(w)
            if w["mode"] == "one":
                plain[w["source"], w["start"]] = w["pattern"]
        for (code, mode), batch in groups.items():
            if sorted(int(r["start"]) for r in batch) != list(range(1, {"z340": 329, "z408": 379}[code])):
                raise ValueError("Invalid window starts")
            for (capacity, noise), schedule in schedules.items():
                if schedule != "language":
                    continue
                table = reference[capacity, noise]
                x, y = (float(table[q]["mass"]) for q in ("8/8", "0/8"))
                z = []
                for key, exact in (("one", x), (capacity, y)):
                    p = math.exp(float(target[f"log_{key}"]))
                    z.append((p - exact) / (p * float(target[f"rse_{key}"])))
                def score(r):
                    return float(r["log_one"]) - float(r[f"log_{capacity}"])
                def error(r):
                    return math.hypot(float(r["rse_one"]), float(r[f"rse_{capacity}"]))
                gap = [score(r) for r in batch]
                se = [error(r) for r in batch]
                yield (name, code, capacity, mode, len(gap), len({w["pattern"] for w in batch}),
                       sum(int(r["unique"]) == 8 for r in batch),
                       sum(sorted(Counter(r["pattern"]).values()) == [1,1,1,1,2,2,2,3] for r in batch),
                       sum(plain[code, r["start"]] == r["pattern"] for r in batch),
                       sum(t > 0 for t in gap), sum(abs(t) < 2 * e for t, e in zip(gap, se, strict=True)),
                       math.exp(statistics.median(gap)), math.exp(max(gap)), sum(t >= math.log(x / y) for t in gap),
                       x / y, statistics.quantiles(se, n=10)[8], *z)


def direct_check(records, label):
    if not records[0]["observed_" + label]:
        return "", ""
    actual = [float(r["observed_" + label]) for r in records]
    residual = [a - float(r[label]) for r, a in zip(records, actual, strict=True)]
    delta = statistics.mean(residual)
    sigma = uncertainty(residual)
    if sigma < 1.e-14:
        if abs(delta) > 1.e-12:
            raise ValueError("Deterministic counts disagree")
        return statistics.mean(actual), 0
    return statistics.mean(actual), delta / sigma


def conditional(directory):
    yield ("reference", "context", "capacity", "error", "q", "mass_ratio", "eight", "eight_se", "observed_eight",
           "eight_z", "profile", "profile_se", "observed_profile", "profile_z", "given_eight", "given_eight_se",
           "given_profile", "given_profile_se", "vs_exchangeable", "vs_exchangeable_se")
    arrangements = math.factorial(13) // (math.factorial(3) * 2**3 * math.factorial(3) * math.factorial(4))
    for name in models:
        for context in (["reset", "after"] if name.endswith("5") else ["reset"]):
            values = sparse(directory, name, context)
            groups = defaultdict(list)
            for r in read(directory / f"frequency-{name}-{context}.tsv"):
                g = groups[r["capacity"], r["error"], r["q"]]
                if int(r["block"]) != len(g):
                    raise ValueError("Lost sample block")
                g.append(r)
            if len(groups) != len(schedules) * 8 or any(len(v) != 64 for v in groups.values()):
                raise ValueError("Incomplete sample")
            for key, table in values.items():
                original = groups[*key, "0/8"]
                for q in (*nodes, "flat"):
                    records = groups[*key, q]
                    prob = float(table[q]["mass"])
                    baseline = float(table["0/8"]["mass"])
                    estimates = []
                    ratios = []
                    for label in ("eight", "profile"):
                        samples = [float(r[label]) for r in records]
                        estimates.extend((statistics.mean(samples), uncertainty(samples), *direct_check(records, label)))
                        ratios.extend(ratio([prob / baseline * float(r[label]) for r in original], samples))
                    relative = ratio([prob * arrangements] * len(samples), samples)
                    yield (name, context, *key, q, prob / baseline, *estimates, *ratios, *relative)


if __name__ == "__main__":
    root = Path(sys.argv[1])
    write(root / "windows.tsv", compare_windows(root))
    write(root / "conditional.tsv", conditional(root))
