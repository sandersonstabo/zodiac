import sys
from pathlib import Path

from catalog import write
from complete import Frame
from families import expand
from ranking import models, ranked, read, valid_pair, verify


def units(data, path, pad, n):
    f = Frame.load(data, pad, n)
    rows = read(path / f"words-{pad}-{n}.tsv")
    for row in rows:
        if row["operation"] == "exact":
            k = f"{pad}{n}-{row['angle_start']}-{row['distance_start']}"
            yield k, (f, row | {s: "" for s in ("angle_number", "angle_name", "distance_number", "distance_name")})


def records(data, path, pad):
    for n in (5, 6):
        for k, (f, row) in units(data, path, pad, n):
            for values in expand(f, row):
                yield k, *values


def analyze(data, path, runs, variants=models, cut=False):
    pads = (0,) if cut else (0, 1)
    widths = (5,) if cut else (5, 6)
    specs = {k: v for p in pads for n in widths for k, v in units(data, path, p, n)}
    for model in variants:
        for p in pads:
            filename = model if cut else f"unit-{p}-{model}"
            table = ranked(runs / f"{filename}.tsv")
            if set(table) != {(k, "literal") for k in specs if k[0] == str(p)}:
                raise ArithmeticError("Missing placements")
            for (k, form), group in table.items():
                f, row = specs[k]
                if len(group) != 8:
                    raise ArithmeticError("Wrong list size")
                for r in group:
                    if not verify(*valid_pair((f, row), form, r)):
                        raise ArithmeticError("Invalid pair")
                    yield (
                        model,
                        k,
                        row["readings"],
                        r["rank"],
                        r["x"],
                        r["y"],
                        r["x_log"],
                        r["y_log"],
                        r["joint"],
                        r["nodes"],
                        r["leaves"],
                    )


if __name__ == "__main__":
    data, path, dest = map(Path, sys.argv[1:4])
    if len(sys.argv) > 4:
        p = int(sys.argv[4])
        dest.mkdir(exist_ok=True, parents=True)
        write(dest / f"units-{p}.tsv", "id x y normalized costs stock count", records(data, path, p))
    else:
        write(
            dest / "pairs.tsv",
            "model id readings rank x y x_log y_log joint nodes leaves",
            analyze(data, path, dest),
        )
