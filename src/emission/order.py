from collections import defaultdict
from pathlib import Path
import math
import sys

from report import read, write


def rankings(raw, results, names, left, right, prefix):
    yield ("reference", "context", "capacity", "error", "measure", "rank", "first_fixed", "last_fixed",
           "nonzero", "value", "winner", "winner_value", "relative_to_set", "best_fill", "best_share",
           "effective", "match_boost", "pattern_boost", "language_boost")
    control = {(r["reference"], r["context"], r["capacity"], r["error"]): r
               for r in read(results / f"{prefix}anchored.tsv") if r["feature"] == "NOT_MAN"}
    for name in names:
        scale = {(context, r["capacity"], r["error"]): float(r["mass"]) for context in (left, right)
                 for r in read(results / f"anchors-{name}-{context}.tsv")}
        values = defaultdict(dict)
        for row in read(raw / f"{prefix}{name}.tsv"):
            values[row["capacity"], row["error"]][row["first"], row["last"]] = row
        fills = defaultdict(list)
        for row in read(results / f"{prefix}fills-{name}.tsv"):
            fills[row["capacity"], row["error"]].append(row)
        target = "NOT", "MAN"
        for key, group in values.items():
            item = group[target]
            if len(group) != 128 ** 2 or len(fills[key]) != 676:
                raise ValueError("Missing combinations")
            boosts = (float(item[f"{right}_mass"]) / float(item[f"{left}_mass"]),
                      scale[right, *key] / scale[left, *key],
                      float(item[f"{right}_prior"]) / float(item[f"{left}_prior"]))
            for ctx in (left, right):
                p = {(x, y): float(r[f"{ctx}_mass"]) / scale[ctx, *key] for (x, y), r in group.items()}
                ratios = {k: v / float(group[k][f"{ctx}_prior"]) for k, v in p.items()}
                test = control[name, ctx, *key]
                total = float(item[f"{ctx}_mass"])
                assert math.isclose(sum(float(r[ctx]) for r in fills[key]), total, rel_tol=1e-12)
                for metric, order in (("posterior", p), ("ratio", ratios)):
                    level = order[target]
                    assert math.isclose(level, float(test[metric]), rel_tol=1e-8)
                    stronger = [(x, y) for (x, y), v in order.items() if v > level]
                    winner = max(order, key=order.get)
                    yield (name, ctx, *key, metric, 1 + len(stronger),
                           1 + sum(x == target[0] for x, y in stronger), 1 + sum(y == target[1] for x, y in stronger),
                           sum(v > 0 for v in order.values()), level, "_".join(winner), order[winner],
                           level / sum(order.values()), item[f"{ctx}_best"], float(item[f"{ctx}_peak"]) / total,
                           total ** 2 / float(item[f"{ctx}_sq"]), *boosts)


def alternatives(results, names, left, right, prefix):
    yield ("reference", "context", "capacity", "error", "feature", "rank", "label", "probability", "boost")
    for name in names:
        masses = defaultdict(lambda: defaultdict(float))
        for row in read(results / f"{prefix}fills-{name}.tsv"):
            for feat, value in (("e", row["e"]), ("hook", row["hook"]), ("fill", row["e"] + row["hook"])):
                for ctx in (left, right):
                    masses[row["capacity"], row["error"], feat, ctx][value] += float(row[ctx])
        for (cap, err, feat, ctx), group in masses.items():
            total = sum(group.values())
            for i, label in enumerate(sorted(group, key=group.get, reverse=True), start=1):
                if i > 10 and label not in ("IR", "AY", "A", "I", "L", "R", "Y"):
                    continue
                v = masses[cap, err, feat, left][label]
                gain = masses[cap, err, feat, right][label] / v if v else ""
                yield name, ctx, cap, err, feat, i, label, group[label] / total, gain


if __name__ == "__main__":
    folder = Path(sys.argv[2])
    word = len(sys.argv) == 4 and sys.argv[3] == "word"
    panels = ("brown5", "books5") if word else ("brown3", "books3", "brown4", "brown5", "books5")
    modes = ("start", "after", "word-") if word else ("reset", "cue", "")
    write(folder / f"{modes[2]}trigrams.tsv", rankings(Path(sys.argv[1]), folder, panels, *modes))
    write(folder / f"{modes[2]}alternatives.tsv", alternatives(folder, panels, *modes))
