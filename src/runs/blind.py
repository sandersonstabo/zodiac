import sys
from collections import Counter, defaultdict
from itertools import pairwise
from pathlib import Path

from catalog import write
from holes import Source
from ranking import fits, panel, read, valid_pair, verify

networks = ("books3", "brown3", "books5", "brown5")
tolerance = 2250


def prepare(path):
    ids = {f"05-{j}" for j, row in enumerate(read(path / "words" / "blocks-0-5.tsv"), 1) if row["kind"] == "swap"}
    fields = "id x y normalized costs stock count"

    def rows():
        for f in ("controls", "families"):
            for r in read(path / "words" / (f + ".tsv")):
                if f == "controls" or r["id"] in ids:
                    yield (r[k] for k in fields.split())

    root = path / "channel"
    root.mkdir(exist_ok=True, parents=True)
    write(root / "input.tsv", fields, rows())


def split(path):
    by = defaultdict(list)
    for r in read(path):
        by[r["id"]].append(r)
    return by


def validate(first, second):
    if not first or not second or len(first) != min(8, len(second)):
        raise ArithmeticError("Inconsistent search depth")
    fields = ["x", "y", "center", "total", "same", "best_mass", "before", "after", "site"]
    if any(any(a[k] != b[k] for k in fields) for a, b in zip(first, second[:8], strict=True)):
        raise ArithmeticError("Inconsistent leaders")
    for result in (first, second):
        if len({(r["x"], r["y"]) for r in result}) != len(result):
            raise ArithmeticError("Repeated candidate")
        if int(result[-1]["total"]) - int(result[-1]["bound"]) <= tolerance:
            raise ArithmeticError("Unseen alternatives within rounding range")
        if any(int(a["total"]) - int(b["total"]) <= tolerance for a, b in pairwise(result)):
            raise ArithmeticError("Ambiguous order")
        for j, r in enumerate(result, 1):
            pos = int(r["site"]) - 1
            if int(r["rank"]) != j or r["center"] != result[0]["center"]:
                raise ArithmeticError("Inconsistent row")
            if pos >= 0 and ((r["x"] + r["y"])[pos] != r["before"] or r["before"] == r["after"]):
                raise ArithmeticError("Mistaken replacement")
            if int(r["same"]) + int(r["best_mass"]) > int(r["total"]):
                raise ArithmeticError("Contribution exceeds sum")


def correction(source, i, j, row, mask):
    idx = int(row["site"]) - 1
    if idx < 0:
        return "-", 0, 0, 0
    index = (i + idx if idx < 13 else j + idx - 13) - 1
    a = source.edits.get(index)
    value = (mask["x"] + mask["y"])[idx]
    keep = int(a == row["after"] and row["before"] == source.text[index])
    return a or "-", int(value.islower()), int(bool(a)), keep


def reports(data, build):
    cases = panel(data, build / "words")
    controls = {r["id"]: r for r in read(build / "words" / "masks.tsv")}
    sources = {name: Source.load(data, name) for name in ("z408", "z340")}
    prior = {
        (r["model"].removesuffix("-reset"), r["id"]): int(r["rank"])
        for r in read(build / "pairs" / "recovery.tsv")
        if r["form"] == "literal"
    }
    swaps = {key for key, (_, r) in cases.items() if key.startswith("05-") and r["kind"] == "swap"}
    all_ids = set(controls) | {"key-" + k for k in controls} | swaps
    for model in networks:
        a, b = (split(build / path / (model + ".tsv")) for path in ("certified", "ninth"))
        if set(a) != all_ids or set(b) != all_ids:
            raise ArithmeticError("Incomplete cases")
        for k, rows in b.items():
            validate(a[k], rows)
            if k.startswith("key-"):
                test = controls[k[4:]]
                if len(rows) != 1 or (rows[0]["x"], rows[0]["y"]) != (test["actual_x"], test["actual_y"]):
                    raise ArithmeticError("Incorrect reference")
                continue
            if len(rows) != 9:
                raise ArithmeticError("Missing ninth reading")
            if k in swaps:
                for r in rows:
                    if not verify(*valid_pair(cases[k], "literal", r | {"scored": r["y"]})):
                        raise ArithmeticError("Not cipher compatible")
                continue
            src, u, v = k.split("-")
            mask = controls[k]
            for r in rows:
                if not fits(mask, r["x"], r["y"], r["y"], "literal"):
                    raise ArithmeticError("Not a true completion")
            rank = next(
                (j for j, r in enumerate(rows[:8], 1) if (r["x"], r["y"]) == (mask["actual_x"], mask["actual_y"])),
                0,
            )
            winner = rows[0]
            extra = correction(sources[src], int(u), int(v), winner, mask)
            strong = int(int(winner["best_mass"]) > int(winner["same"]))
            margin = int(rows[7]["total"]) - int(rows[8]["total"])
            yield (
                model,
                k,
                src,
                mask["hidden_edits"],
                prior[model, k],
                rank,
                strong,
                *extra,
                margin,
                rows[8]["bound"],
                winner["rounds"],
                winner["seen"],
            )


def counts(path):
    groups = defaultdict(Counter)
    for r in read(path):
        for category in ("all", r["source"], "edited" if int(r["edits"]) else "other"):
            g = groups[r["model"], category]
            before, after = int(r["literal"]), int(r["blind"])
            g["trials"] += 1
            g["first"] += after == 1
            g["eight"] += bool(after)
            g["gain"] += after == 1 and before != 1
            g["loss"] += after != 1 and before == 1
            if int(r["favored"]):
                g["favored"] += 1
                g["visible"] += r["hidden"] == "0"
                g["archived"] += int(r["listed"])
                g["matches"] += int(r["matched"])
    for key, g in groups.items():
        yield (
            *key,
            *(
                g[k]
                for k in ["trials", "first", "eight", "gain", "loss", "favored", "visible", "archived", "matches"]
            ),
        )


def opportunities(data, build):
    masks = {m["id"]: m for m in read(build / "words" / "masks.tsv")}
    sources = {name: Source.load(data, name) for name in ("z408", "z340")}
    for model in networks:
        live = split(build / "ninth" / (model + ".tsv"))
        normal = split_forms(build / "checks" / (model + "-reset.tsv"))
        counts = defaultdict(Counter)
        for key, mask in masks.items():
            source, a, b = key.split("-")
            src = sources[source]
            answer = live[key][0]
            winner = answer["x"] + answer["y"]
            original = normal[key]["x"] + normal[key]["y"]
            positions = [*range(int(a) - 1, int(a) + 12), *range(int(b) - 1, int(b) + 31)]
            flagged = int(answer["best_mass"]) > int(answer["same"])
            for j, (c, site) in enumerate(zip(mask["x"] + mask["y"], positions, strict=True)):
                if c.isupper() and not winner[j] == original[j] == c:
                    raise ArithmeticError("Incorrect fixed answer")
                right = src.text[site]
                change = flagged and int(answer["site"]) == j + 1
                for group in ("all", "hidden" if c.islower() else "visible"):
                    g = counts[source, site, group]
                    g["n"] += 1
                    g["same"] += right == original[j]
                    g["blind"] += right == winner[j]
                    g["called"] += change
                    g["matches"] += change and winner[j] == right and answer["after"] == src.edits.get(site)
        for (source, site, role), g in sorted(counts.items()):
            src = sources[source]
            tag = "substitution" if src.edits.get(site) else "omission" if site in src.edits else "other"
            yield (
                model,
                source,
                site + 1,
                role,
                tag,
                src.text[site],
                src.edits.get(site) or "-",
                *(g[k] for k in ("n", "same", "blind", "called", "matches")),
            )


def split_forms(path):
    return {r["id"]: r for r in read(path) if r["rank"] == "1" and r["spelling"] == "literal"}


def balanced(path):
    grouping = defaultdict(list)
    for r in read(path):
        for tag in ("all", r["type"]):
            for code in ("all", r["source"]):
                grouping[r["model"], code, r["role"], tag].append(r)
    for key, rows in grouping.items():
        yield (
            *key,
            len(rows),
            sum(int(r["called"]) > 0 for r in rows),
            sum(int(r["matches"]) > 0 for r in rows),
            *(
                round(sum(int(r[col]) / int(r["trials"]) for r in rows) / len(rows), 10)
                for col in ("literal", "blind", "called", "matches")
            ),
        )


def report(data, build, dest):
    dest.mkdir(parents=True, exist_ok=True)
    write(
        dest / "blind.tsv",
        "model id source edits literal blind favored proposed hidden listed matched margin bound rounds seen",
        reports(data, build),
    )
    write(
        dest / "blind-summary.tsv",
        "model class trials first eight gain loss favored visible archived matches",
        counts(dest / "blind.tsv"),
    )
    write(
        dest / "blind-sites.tsv",
        "model source position role type letter proposal trials literal blind called matches",
        opportunities(data, build),
    )
    write(
        dest / "blind-balanced.tsv",
        "model source role type sites flagged correct literal blind call_rate hit_rate",
        balanced(dest / "blind-sites.tsv"),
    )


if __name__ == "__main__":
    if len(sys.argv) == 2:
        prepare(Path(sys.argv[1]))
    else:
        report(*map(Path, sys.argv[1:]))
