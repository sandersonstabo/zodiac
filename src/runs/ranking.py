import csv
import math
import sys
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median

from catalog import write
from complete import Frame
from families import restore

models = tuple(f"{name}{size}" for name in ("brown", "books") for size in ("3-reset", "5-reset", "5-after"))
forms = ("literal", "normalized")


def read(path):
    with path.open() as inp:
        yield from csv.DictReader(inp, delimiter="\t")


def ranked(path):
    table = defaultdict(list)
    for row in read(path):
        item = row["id"], row["spelling"]
        block = table[item]
        if int(row["rank"]) != len(block) + 1:
            raise ArithmeticError("Out of order")
        if not block:
            if int(row["leaves"]) > int(row["nodes"]) or not int(row["leaves"]):
                raise ArithmeticError("Invalid search size")
        elif float(row["joint"]) > float(block[-1]["joint"]) + 1e-8:
            raise ArithmeticError("Wrong rank")
        if any((a["x"], a["y"]) == (row["x"], row["y"]) for a in block):
            raise ArithmeticError("Repeated entry")
        expected = float(row["x_log"]) + 32 * float(row["scored_log"]) / len(row["scored"])
        if not math.isclose(expected, float(row["joint"]), abs_tol=1e-8, rel_tol=0):
            raise ArithmeticError("Incorrect score")
        if item[1] == "literal" and (row["y"] != row["scored"] or row["scored_log"] != row["y_log"]):
            raise ArithmeticError("Expected literal reading")
        block.append(row)
    return table


def panel(data, inputs):
    cases = {}
    for p in (0, 1):
        for n in (5, 6):
            frame = Frame.load(data, p, n)
            for j, row in enumerate(read(inputs / f"blocks-{p}-{n}.tsv"), 1):
                cases[f"{p}{n}-{j}"] = frame, row
    return cases


def verify(frame, x, y):
    raw = frame.layout.x + frame.layout.y
    key = dict(zip(raw, x + y, strict=True))
    return "".join(key[s] for s in raw) == x + y and frame.layout.verify(key, *frame.profiles)


def valid_pair(case, form, r):
    frame, block = case
    restored = restore(block, r["y"])
    if r["scored"] != (r["y"] if form == "literal" else restored):
        raise ArithmeticError("Incorrect word scoring")
    return frame, r["x"], r["y"]


def leaders(data, build):
    pool = panel(data, build / "words")
    checked = set()
    for model in models:
        score = ranked(build / "ranked" / f"{model}.tsv")
        if set(score) != {(i, t) for i in pool for t in forms}:
            raise ValueError("Incomplete table")
        for (i, form), rows in score.items():
            _frame, block = case = pool[i]
            if len(rows) != min(8, int(block["readings"])):
                raise ValueError("Missing top pair")
            for r in rows:
                key = valid_pair(case, form, r)
                if key not in checked:
                    if not verify(*key):
                        raise ValueError("Pair fails rotation")
                    checked.add(key)
            r = rows[0]
            changed = block["angle"] if block["side"] == "RADIANS" else block["distance"]
            yield (
                model,
                i,
                form,
                i[0],
                i[1],
                block["kind"],
                block["side"],
                block["changed"],
                changed,
                block["angle_start"],
                block["distance_start"],
                block["angle_name"],
                block["distance_name"],
                block["readings"],
                r["x"],
                r["y"],
                r["scored"],
                r["x_log"],
                r["y_log"],
                r["joint"],
                rows[-1]["joint"],
                r["nodes"],
                r["leaves"],
            )


def fits(item, x, y, scored, form):
    mask = item["x"] + item["y"]
    mapping = dict(zip(mask, x + y, strict=True))
    if any(mapping[c] != c for c in mapping if c.isupper()):
        return False
    if len(set(x)) != 8 or "".join(mapping[c] for c in mask) != x + y:
        return False
    if "".join(mapping.get(c, c) for c in item["normalized" if form == "normalized" else "y"]) != scored:
        return False
    cost = Counter()
    for j, d in enumerate(item["costs"]):
        cost[mapping[chr(97 + j)]] += int(d)
    return all(cost[c] <= int(item["stock"][ord(c) - 65]) for c in cost)


def outcome(source, form, ranks, answer):
    x, y = source["actual_x"], source["actual_y"]
    if (answer["x"], answer["y"]) != (x, y) or answer["scored"] != (
        source["actual_normalized"] if form == "normalized" else y
    ):
        raise ValueError("Incorrect control truth")
    for row in [*ranks, answer]:
        if not fits(source, row["x"], row["y"], row["scored"], form):
            raise ValueError("Inconsistent mask result")
    first = ranks[0]
    gap = float(first["joint"]) - float(answer["joint"])
    rank = next((j + 1 for j, r in enumerate(ranks) if (r["x"], r["y"]) == (x, y)), 0)
    if gap < -1e-8 or (rank == 0 and float(ranks[-1]["joint"]) < float(answer["joint"]) - 1e-8):
        raise ArithmeticError("Truth outranks list")
    unknown = source["x"] + source["y"]
    match = [c == d for c, d in zip(first["x"] + first["y"], x + y, strict=True)]
    groups = [match[unknown.index(t)] for t in "abcdef"]
    missing = sum(c.islower() for c in unknown)
    clustered = any(a.islower() and b.islower() for a, b in zip(source["y"], source["y"][1:]))
    return (
        int(source["y"] != source["normalized"]),
        source["hidden_edits"],
        int(clustered),
        rank,
        sum(groups[:2]),
        int(groups[2]),
        sum(groups[3:]),
        sum(groups),
        sum(match) - 45 + missing,
        missing,
        first["x"],
        first["y"],
        answer["joint"],
        first["joint"],
        round(gap, 8),
    )


def controls(build):
    masks = {row["id"]: row for row in read(build / "words" / "masks.tsv")}
    for model in models:
        table = ranked(build / "checks" / f"{model}.tsv")
        if set(table) != {(prefix + i, t) for i in masks for prefix in ("", "key-") for t in forms}:
            raise ValueError("Missing controls")
        for form in forms:
            for i, case in masks.items():
                (truth,) = table["key-" + i, form]
                rows = table[i, form]
                if len(rows) != min(8, int(case["count"])):
                    raise ArithmeticError("Incomplete list")
                yield model, form, i, i.split("-")[0], *outcome(case, form, rows, truth)


def assess(path):
    groups = defaultdict(list)
    for r in read(path):
        for k in (
            "all",
            r["source"],
            "edited" if int(r["hidden_edits"]) else "unchanged",
            "adjacent" if int(r["adjacent_y"]) else "isolated",
            "visible" if int(r["visible"]) else "none",
        ):
            groups[r["model"], r["form"], k].append(r)
    for key, rows in groups.items():

        def total(column, items=rows):
            return sum(int(r[column]) for r in items)

        yield (
            *key,
            len(rows),
            sum(r["rank"] == "1" for r in rows),
            sum(r["rank"] != "0" for r in rows),
            *(total(k) for k in ("shared", "single", "long", "groups", "letters", "missing")),
            median(float(r["loss"]) for r in rows),
        )


def summarize(data, build, out):
    out.mkdir(exist_ok=True, parents=True)
    write(
        out / "recovery.tsv",
        "model form id source visible hidden_edits adjacent_y rank shared single long groups letters missing best_x best_y actual_log best_log loss",
        controls(build),
    )
    write(
        out / "scores.tsv",
        "model form subset trials first eight shared single long groups letters missing loss",
        assess(out / "recovery.tsv"),
    )
    write(
        out / "leaders.tsv",
        "model id form pad length edit side changed unit angle_start distance_start angle_name distance_name readings x y scored x_log y_log joint last nodes leaves",
        leaders(data, build),
    )


if __name__ == "__main__":
    summarize(*map(Path, sys.argv[1:]))
