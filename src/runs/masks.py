import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from string import ascii_uppercase

from catalog import variants, write
from copied import letters
from ranking import read

scales = ("early", "earlyLimited", "english", "englishLimited", "union", "unionLimited")


def complete(x, mask):
    fixed = letters(x, mask)
    if not fixed or any(c not in ascii_uppercase + "?" for c in mask):
        raise ValueError("Invalid fixed letters")
    open_signs = [c for c, a in fixed.items() if a == "?"]
    if len(open_signs) != 3:
        raise ValueError("Expected three unassigned signs")
    for values in product(ascii_uppercase, repeat=3):
        fixed.update(zip(open_signs, values, strict=True))
        yield "".join(fixed[c] for c in x)


def index(data, out):
    _, x, _ = next(variants(data / "raw"))
    masks = defaultdict(Counter)
    for r in read(out / "cases.tsv"):
        if r["letters"] == "1":
            masks[r["mask"]][r["edit"] == "0"] += 1
    if not masks or len({"".join("?" if c == "?" else "-" for c in m) for m in masks}) != 1:
        raise ValueError("Expected same unknown sites")
    return x, masks


def expand(data, out, tmp):
    x, masks = index(data, out)
    tmp.mkdir(parents=True, exist_ok=True)
    write(tmp / "all.tsv", "x", ((u,) for m in sorted(masks) for u in complete(x, m)))


def analyze(data, out, tmp):
    signs, masks = index(data, out)
    example = next(iter(masks))
    total = defaultdict(Counter)
    records = []
    for g in read(tmp / "grades.tsv"):
        x = g["x"]
        m = "".join("?" if a == "?" else b for a, b in zip(example, x, strict=True))
        if m not in masks or not letters(signs, x):
            raise ValueError("Unknown key")
        count = total[m, len(set(x)) == 8]
        count["size"] += 1
        for scale in scales:
            steps = int(g[scale + "Edits"])
            if steps <= 1:
                count[scale, steps] += 1
        if g["earlyEdits"] != "2" or g["unionEdits"] == "0" or g["unionLimitedEdits"] != "2":
            records.append((m, len(set(x)), *g.values()))
    summary = []
    for mask, rows in sorted(masks.items()):
        if sum(total[mask, b]["size"] for b in [False, True]) != 26**3:
            raise ValueError("Missing grades")
        for b in [False, True]:
            count = total[mask, b]
            summary.append(
                (
                    mask,
                    rows[True],
                    rows[False],
                    int(b),
                    count["size"],
                    *(count[k, i] for k in scales for i in range(2)),
                )
            )
    write(
        out / "scores.tsv",
        "mask exactSources changedSources simple readings "
        + " ".join(k + t for k in scales for t in ["Exact", "More"]),
        summary,
    )
    write(
        out / "selected.tsv",
        "mask distinct x " + " ".join(k + t for k in scales for t in ["Edits", "Cost", "Words"]),
        records,
    )


if __name__ == "__main__":
    {"expand": expand, "analyze": analyze}[sys.argv[1]](*map(Path, sys.argv[2:]))
