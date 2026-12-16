import sys
from pathlib import Path

from alternatives import Phrases, models
from catalog import write
from families import expand
from ranking import ranked, read, verify

from spacing import mask
from units import angle, distance


def cases(data, root):
    for width in (5, 6):
        panel = models(data, 0, width)
        for i, item in enumerate(read(root / f"placements-0-{width}.tsv")):
            name = item["inventory"]
            if name not in ("early", "late"):
                continue
            pair = Phrases(
                int(item["angle_start"]) - 1,
                item["angle_name"],
                int(item["distance_start"]) - 1,
                item["distance_name"],
            )
            row = item | {
                "angle_number": pair.number,
                "angle": angle,
                "distance_number": pair.measure,
                "distance": distance,
            }
            yield f"{width}-{name}-{i}", (width, name, panel[name], pair, row)


def prepare(data, root):
    groups = dict(cases(data, root))
    fields = "id x y normalized costs stock count"
    write(
        root / "terms.tsv",
        fields,
        ((key, *entry) for key, (_, _, frame, _, row) in groups.items() for entry in expand(frame, row)),
    )
    write(
        root / "breaks.tsv",
        "id x y",
        ((key, mask([0, 13]), mask(pair.word_breaks())) for key, (_, _, _, pair, _) in groups.items()),
    )


def rest(pair, y):
    blocked = set()
    for i, name, unit in [(pair.i, pair.number, angle), (pair.j, pair.measure, distance)]:
        blocked.update(range(i, i + len(name) + len(unit)))
    return "".join(c for j, c in enumerate(y) if j not in blocked)


def readings(data, root):
    groups = dict(cases(data, root))
    for corpus in ("brown", "books"):
        table = ranked(root / f"{corpus}.tsv")
        if set(table) != {(key, "literal") for key in groups}:
            raise ArithmeticError("Incomplete inventory list")
        for key, (width, name, frame, pair, block) in groups.items():
            rows = table[key, "literal"]
            if len(rows) != min(int(block["readings"]), 8):
                raise ArithmeticError("Missing ranks")
            for r in rows:
                x, y = r["x"], r["y"]
                if not pair.fits(y) or not verify(frame, x, y):
                    raise ArithmeticError("Invalid witness")
                yield (
                    corpus,
                    width,
                    name,
                    *pair.fields(),
                    block["readings"],
                    r["rank"],
                    x,
                    y,
                    rest(pair, y),
                    r["x_log"],
                    r["y_log"],
                    r["joint"],
                    r["nodes"],
                    r["leaves"],
                )


def agreements(root):
    rows = {}
    for r in read(root / "pairs.tsv"):
        key = tuple(r[t] for t in ["corpus", "width", "angle_start", "angle_name", "distance_start", "distance_name"])
        rows.setdefault(key, {}).setdefault(r["inventory"], []).append(r)
    for key, choices in rows.items():
        if len(choices) != 2:
            continue

        def disagree(left, right, field):
            return sum(c != d for c, d in zip(left[field], right[field], strict=True))

        scores = [
            (disagree(left, right, "x"), disagree(left, right, "rest"), int(left["rank"]), int(right["rank"]))
            for left in choices["early"]
            for right in choices["late"]
        ]
        best = min(scores, key=lambda r: (r[0] + r[1], r))
        yield (
            *key,
            len(choices["early"][0]["rest"]),
            *scores[0][:2],
            *best,
            min(z[0] for z in scores),
            min(z[1] for z in scores),
        )


if __name__ == "__main__":
    cmd = sys.argv[1]
    data, root = map(Path, sys.argv[2:])
    if cmd == "prepare":
        prepare(data, root)
    elif cmd == "report":
        write(
            root / "pairs.tsv",
            "corpus width inventory angle_start angle_name distance_start distance_name readings rank x y rest x_log y_log joint nodes leaves",
            readings(data, root),
        )
        write(
            root / "overlap.tsv",
            "corpus width angle_start angle_name distance_start distance_name missing first_x first_y near_x near_y early_rank late_rank min_x min_y",
            agreements(root),
        )
    else:
        raise ValueError("Unknown command")
