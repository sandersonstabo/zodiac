import sys
from itertools import accumulate, combinations
from pathlib import Path

from catalog import write
from holes import Source
from ranking import assess, outcome, ranked, read
from unrestricted import units


def mask(points):
    return sum(1 << i for i in set(points))


def breaks(data, code):
    text = Source.load(data, code).text
    file = "z408-words.txt" if code == "z408" else "z340.txt"
    words = (data / "solutions" / file).read_text().replace("'", "").split()
    if "".join(words) != text:
        raise ValueError("Breaks do not match the cipher")
    return set(accumulate(map(len, words), initial=0))


def select(y, points):
    spans = [(i, j) for i, j in combinations(sorted(points), 2) if y[i:j].isupper()]
    choices = [
        (abs(j - i - 6) + abs(l - k - 7), i, j, k, l) for (i, j), (k, l) in combinations(spans, 2) if j <= k
    ]
    if choices:
        return min(choices)[1:]
    if len(spans) != 1:
        raise ValueError("No nonempty whole span")
    return spans[0]


def controls(data, path):
    sets = {code: breaks(data, code) for code in ("z408", "z340")}
    for case in read(path / "masks.tsv"):
        name, u, v = case["id"].split("-")
        p, q = int(u) - 1, int(v) - 1
        start = {i - p for i in sets[name] if i - p in {0, 13}}
        words = {i - q for i in sets[name] if 0 <= i - q <= 32}
        end = words & {0, 32}
        spans = select(case["y"], words)
        yield case["id"], mask(start), mask(end), mask(end | set(spans)), "-".join(map(str, spans))


def targets(data, path, pad):
    for n in (5, 6):
        for name, (_, row) in units(data, path, pad, n):
            a, b = int(row["angle_start"]) - 1, int(row["distance_start"]) - 1
            yield name, mask({0, 13}), mask({0, b, b + 6, a, a + 7, 32})


def prepare(data, inputs, keys, out):
    out.mkdir(exist_ok=True, parents=True)
    panel = list(controls(data, inputs))
    write(out / "selected.tsv", "id x outer y spans", panel)
    for cond, index in [("outer", 2), ("inner", 3)]:
        write(
            out / f"{cond}.tsv",
            "id x y",
            ((prefix + r[0], r[1], r[index]) for r in panel for prefix in ("", "key-")),
        )
    for pad in (0, 1):
        write(out / f"units-{pad}.tsv", "id x y", targets(data, keys, pad))


def recovery(root, dest):
    for corpus in ("brown", "books"):
        for mode in ("plain", "outer", "start", "edges"):
            path = root / "checks" / f"{corpus}5-reset.tsv" if mode == "plain" else dest / f"{corpus}-{mode}.tsv"
            table = ranked(path)
            for item in read(root / "words" / "masks.tsv"):
                name = item["id"]
                rows = table[name, "literal"]
                (truth,) = table["key-" + name, "literal"]
                if len(rows) != min(8, int(item["count"])):
                    raise ValueError("Truncated controls")
                yield (
                    corpus + "-" + mode,
                    "literal",
                    name,
                    name.split("-")[0],
                    *outcome(item, "literal", rows, truth),
                )


def summarize(root, dest):
    write(
        dest / "recovery.tsv",
        "model form id source visible hidden_edits adjacent_y rank shared single long groups letters missing best_x best_y actual_log best_log loss",
        recovery(root, dest),
    )
    write(
        dest / "scores.tsv",
        "model form subset trials first eight shared single long groups letters missing loss",
        assess(dest / "recovery.tsv"),
    )


if __name__ == "__main__":
    command = sys.argv[1]
    args = list(map(Path, sys.argv[2:]))
    if command == "compare":
        summarize(*args)
    elif command == "prepare":
        prepare(*args)
    elif command in ("report", "cut"):
        from unrestricted import analyze

        cut = command == "cut"
        options = ("omitX", "omitY") if cut else ("edges", "cue")
        modes = [name + "-" + mode for name in ("brown", "books") for mode in options]
        write(
            args[-1] / ("cut.tsv" if cut else "pairs.tsv"),
            "model id readings rank x y x_log y_log joint nodes leaves",
            analyze(*args, variants=modes, cut=cut),
        )
    else:
        raise ValueError("Unknown operation")
