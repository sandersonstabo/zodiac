import math
import sys
from collections import defaultdict
from pathlib import Path

from report import read, write


def close(a, b):
    if not math.isclose(a, b, rel_tol=2e-10):
        raise ValueError(f"Probability mismatch {a}, {b}")


def terms(r):
    p = tuple(float(r[f"step{i}"]) for i in range(1, len(r["reading"]) + 1))
    if any(not 0 < x <= 1 for x in p):
        raise ValueError("Invalid character probability")
    close(math.prod(p), float(r["weight"]))
    close(float(r["weight"]) / float(r["mass"]), float(r["probability"]))
    if not 0 < float(r["probability"]) <= float(r["opening"]) * (1 + 1e-10) <= 1 + 1e-10:
        raise ValueError("Invalid opening probability")
    return p


def shift(base, current):
    if base["reading"] != current["reading"]:
        raise ValueError("Mismatched readings")

    def ratio(k):
        return float(current[k]) / float(base[k])

    factors = [b / a for a, b in zip(terms(base), terms(current), strict=True)]
    initial = math.prod(factors[:5])
    suffix = math.prod(factors[5:])
    change = ratio("probability")
    opening = ratio("opening")
    within = change / opening
    close(initial * suffix, ratio("weight"))
    close(initial * suffix / ratio("mass"), change)
    index = min(range(len(factors)), key=factors.__getitem__)
    fragment = base["reading"][max(0, index - 4) : index + 1]
    return (
        initial,
        suffix,
        ratio("weight"),
        ratio("mass"),
        change,
        opening,
        within,
        index + 1,
        fragment,
        factors[index],
    )


def baseline(build, folder, model, data):
    ranks = {r["text"]: r for r in read(build / "leaders" / f"{model}.tsv")}
    openings = {r["prefix"]: r for r in read(folder / f"openings-{model}.tsv")}
    if len(ranks) != 32768 or len(openings) != 256:
        raise ValueError("Incomplete previous ranks")
    for text, row in data.items():
        prior = ranks.get(text)
        if prior is None:
            if int(row["rank"]) != 0:
                raise ValueError("Previously unranked")
        else:
            if prior["rank"] != row["rank"]:
                raise ValueError("New ranking differs")
            close(float(row["weight"]), float(prior["mass"]))
            close(float(row["probability"]), float(prior["probability"]))
        if text[:5] in openings:
            close(float(row["opening"]), float(openings[text[:5]]["probability"]))


def counts(root, omitted):
    names = sorted(set(omitted) - {"full", "november", "general", "july"}) + ["1969-11-09-chronicle.txt"]
    if len(names) != 7 or sum(x.startswith("1969-07-31") for x in names) != 3:
        raise ValueError("Incomplete document list")
    lengths = {f: sum(c.isascii() and c.isalpha() for c in (root / f).read_text()) for f in names}
    n = sum(lengths.values())
    return {
        "general": 0,
        "full": n,
        "july": n - sum(x for f, x in lengths.items() if f.startswith("1969-07-31")),
        "november": n - lengths.pop("1969-11-09-chronicle.txt"),
        **{f: n - x for f, x in lengths.items()},
    }


def analyze(build, folder, corpus):
    rows = defaultdict(lambda: defaultdict(dict))
    for r in read(folder / f"influence-{corpus}.tsv"):
        if r["corpus"] != corpus or len(r["reading"]) != 13:
            raise ValueError("Unexpected context")
        texts = rows[r["context"]][r["omit"]]
        if r["reading"] in texts:
            raise ValueError("Repeated reading")
        terms(r)
        texts[r["reading"]] = r

    if rows.keys() != {"reset", "after"}:
        raise ValueError("Missing column")
    length = counts(build / "inputs" / "letters", rows["reset"])
    tracked = set.intersection(*(set(v) for groups in rows.values() for v in groups.values()))
    if len(tracked) < 13:
        raise ValueError("Missing tracked readings")
    for context, groups in sorted(rows.items()):
        model = f"{corpus}5-{context}"
        if length.keys() != groups.keys():
            raise ValueError("Missing document group")
        full = groups["full"]
        baseline(build, folder, model, full)
        for omitted, group in groups.items():
            ranks = sorted(int(r["rank"]) for r in group.values() if 1 <= int(r["rank"]) <= 10)
            if ranks != list(range(1, 11)) or {int(r["letters"]) for r in group.values()} != {length[omitted]}:
                raise ValueError("Invalid rank or length")
            winner = next(t for t, r in group.items() if r["rank"] == "1")
            for t in sorted(tracked):
                x = full[t]
                y = group[t]
                yield (
                    model,
                    omitted,
                    length[omitted],
                    winner,
                    t,
                    x["rank"],
                    y["rank"],
                    float(x["probability"]),
                    float(y["probability"]),
                    *shift(x, y),
                )


def summarize(build, folder):
    columns = (
        "language",
        "omit",
        "letters",
        "winner",
        "reading",
        "before",
        "rank",
        "prior",
        "probability",
        "raw_start",
        "raw_end",
        "raw",
        "normalizer",
        "change",
        "opening",
        "within",
        "weakest",
        "fragment",
        "step",
    )
    values = [columns]
    for corpus in ("brown", "books"):
        values.extend(analyze(build, folder, corpus))
    write(folder / "influence.tsv", values)


if __name__ == "__main__":
    summarize(Path(sys.argv[1]), Path(sys.argv[2]))
