import argparse
import hashlib
from collections import Counter
from fractions import Fraction
from pathlib import Path

from .audit import Model, legal, table, vocabularies
from .support import SHORT, bind, layouts


def routes():
    yield "printed", 1, 1, tuple(range(13))
    template = [int(x)-307 for x in Path("data/solutions/z340-route.tsv").read_text().split() if int(x)>306]
    for start in range(22):
        yield "ending", start+1, 0, tuple(i-start for i in template if start <= i < start+13)
    for step in range(1, 13):
        for start in range(13):
            yield "affine", start+1, step, tuple((start+step*j)%13 for j in range(13))
    for n in range(1, 256):
        def digest(i):
            return hashlib.sha256(f"z13/order/{n}/{i}".encode("ascii")).digest()
        yield "shuffle", n, 0, tuple(sorted(range(13), key=digest))


def orders():
    for family, start, step, cells in routes():
        if sorted(cells) != list(range(13)):
            raise ValueError(cells)
        yield family, start, step, "".join(SHORT[i] for i in cells)


def printed_text(signs, text):
    key = bind(zip(signs, text, strict=True))
    if key is None or Counter(signs) != Counter(SHORT):
        raise ValueError((signs, text))
    return "".join(key[c] for c in SHORT)


def check(row, regression, model, marks):
    signs = row["signs"]
    text = row["reading"]
    printed = printed_text(signs, text)
    domain = row["domain"], 0, 0
    if not legal(printed, domain, marks):
        raise ValueError(("Invalid order", row))
    sample = regression[row["domain"], row["boundary"], row["model"]]
    same = ["readings"]
    if signs == SHORT:
        same.extend(["reading", "segments", "path", "chosen", "total"])
    if any(sample[k] != row[k] for k in same):
        raise ValueError(("Original totals differ", row))
    check_score(row, model)


def check_score(row, model):
    text = row["reading"]
    clipped = row["boundary"] == "clipped"
    noisy = row["model"] == "spelling"
    words = row["segments"].split()
    errors = sum(a != b for a, b in zip("".join(words), text, strict=True))
    path = model.path(words, clipped) * (325 if noisy and not errors else 1)
    a, b = model.mass(text, clipped)
    chosen = 325*a+b if noisy else a
    if errors > noisy or path != int(row["path"]) or int(row["chosen"]) != chosen:
        raise ValueError(("Score mismatch", row))
    if not 0 < path <= chosen <= int(row["total"]):
        raise ValueError(("Reversed bounds", row))


def records(path):
    data = {}
    for row in table(path):
        key = row["signs"], row["domain"], row["boundary"], row["model"]
        if key in data:
            raise ValueError(("Duplicate", key))
        data[key] = row
    return data


def audit(args, data):
    regression = {(r["domain"], r["boundary"], r["model"]): r
                  for r in table(args.baseline) if r["domain"] in ("common", "union")}
    expected = {(s, *key) for _, _, _, s in orders() for key in regression}
    if set(data) != expected:
        raise ValueError(("Missing or extra orders", len(expected-set(data)), len(set(data)-expected)))
    model = Model(next(w for name, w in vocabularies(args.inputs, args.terms) if name == args.model))
    marks = dict(layouts())
    for row in data.values():
        check(row, regression, model, marks)
    print(f"Checked {len(data)} route scores and key completions")


def summarize(data):
    for bound in ("whole", "clipped"):
        for channel in ("spelling", "literal"):
            def value(signs, domain):
                return int(data[signs, domain, bound, channel]["total"])
            def measures(signs):
                a, b = value(signs, "union"), value(signs, "common")
                return a, b, Fraction(a, b)
            print(bound, channel)
            baseline = measures(SHORT)
            for group in ("printed", "ending", "affine", "shuffle"):
                rows = [(i, j, s, *measures(s)) for g, i, j, s in orders() if g == group]
                a = sum(r[3] for r in rows)
                b = sum(r[4] for r in rows)
                best = max(rows, key=lambda r: r[5])
                print(group, len(rows), f"{a/b:.8%}", f"{a/len(rows)/baseline[0]:.6f}",
                      f"{b/len(rows)/baseline[1]:.6f}", best[:3], f"{float(best[5]):.8%}")
            controls = [measures(s) for g, _, _, s in orders() if g == "shuffle"]
            for g, i, j, s in orders():
                if (g, i, j) in {("printed", 1, 1), ("ending", 1, 0), ("affine", 7, 1), ("affine", 1, 6)}:
                    a, b, ratio = measures(s)
                    print(g, i, j, s, f"{float(ratio):.8%}", f"{a/baseline[0]:.6f}", f"{b/baseline[1]:.6f}",
                          sum(1 for _, _, y in controls if y >= ratio), sum(1 for u, _, _ in controls if u >= a))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("scores", type=Path, nargs="?")
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--model", choices=("book", "contemporary", "writer"), default="writer")
    parser.add_argument("--inputs", type=Path, default=Path("build/inputs"))
    parser.add_argument("--terms", type=Path, default=Path("build/outputs/spacing/terms.tsv"))
    args = parser.parse_args()
    if args.scores is None:
        print(*dict.fromkeys(r[-1] for r in orders()), sep="\n")
        return
    data = records(args.scores)
    if args.baseline:
        audit(args, data)
    summarize(data)


if __name__ == "__main__":
    main()
