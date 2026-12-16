import sys
from dataclasses import dataclass
from itertools import combinations, permutations, product
from pathlib import Path

from census import first, keep, save, sources
from chain import inversions, predict
from hidden import order_flags


@dataclass(frozen=True)
class Assignment:
    letters: str
    slots: tuple
    order: str
    width: bool
    one: bool
    two: bool
    full: bool
    restricted: bool
    matches: int
    close: bool
    shifts: tuple

    def passes(self, mask):
        flags = (self.width, self.one, self.two, self.full, self.restricted)
        return all(f or not m for m, f in zip(mask, flags, strict=True))

    def rename(self, table):
        return tuple(sorted(zip(self.letters.translate(table), self.slots, strict=True)))

    def code(self):
        return ",".join(f"{c}{i + 1}" for c, i in zip(self.letters, self.slots, strict=True))


def comparison(x, spots, singletons):
    hits = [0] * len(x)
    nearby = [0] * len(x)
    for c, j in spots.items():
        exact = {(i - singletons[j]) % len(x) for i, s in enumerate(x) if c == s}
        for r in exact:
            hits[r] += 1
        for r in {(s + d) % len(x) for s in exact for d in [-1, 0, 1]}:
            nearby[r] += 1
    best = max(hits)
    return (
        best,
        any(h >= 4 and n == 5 for h, n in zip(hits, nearby, strict=True)),
        tuple(r for r, t in enumerate(hits) if t == best),
    )


def assignments(raw):
    x, y = raw["z13"], raw["z32"]
    alphabet = "".join(c for c in first(x) if c.isupper())
    fixed = {c: y.index(c) for c in set(x) & set(y) if not c.isupper()}
    singletons = {j: i for i, j in enumerate(j for j, s in enumerate(y) if y.count(s) == 1)}
    pool = [i for i in singletons if y[i].isupper()]
    older = set(raw["z408"]) & set(raw["z340"])
    for letters in combinations(alphabet, 3):
        for slots in permutations(pool, 3):
            spots = fixed | dict(zip(letters, slots, strict=True))
            width, both, full, restricted, _ = order_flags(x, spots, older)
            one, two = (
                any(spots.get(b, -100) - spots.get(a, -200) == d for a, b in zip(x, x[d:], strict=False))
                for d in (1, 2)
            )
            if (one and two) != both:
                raise ValueError("Spacing mismatch")
            best, close, shifts = comparison(x, spots, singletons)
            yield Assignment(
                "".join(letters),
                slots,
                "".join(sorted(spots, key=spots.get)),
                width,
                one,
                two,
                full,
                restricted,
                best,
                close,
                shifts,
            )


def matches(raw, rows):
    x, y = raw["z13"], raw["z32"]
    observed = tuple(sorted((c, y.index(c)) for c in set(x) & set(y) if c.isupper()))
    alphabet = "".join(c for c in first(x) if c.isupper())
    all_letters = [str.maketrans(alphabet, "".join(p)) for p in permutations(alphabet)]
    before = first(raw["z340"])
    incoming = predict(before, first(x), True)
    family = [("tests", "total", "best", "ties", "at_least_four", "close", "perfect", "known", "maxima")]
    subsets = [
        (
            "x",
            "distance",
            "observed",
            "tests",
            "threshold",
            "placements",
            "true_letters",
            "true_layout",
            "A_forced",
            "E_forced",
            "M_forced",
        )
    ]
    for mask in product([False, True], repeat=5):
        name = (
            "+".join(
                k for k, f in zip(["width", "adjacent", "skip", "full", "restricted"], mask, strict=True) if f
            )
            or "none"
        )
        options = [r for r in rows if r.passes(mask)]
        best = max(r.matches for r in options)
        top = [r for r in options if r.matches == best]
        four = [r for r in options if r.matches >= 4]
        near = [r for r in options if r.close]
        family.append(
            (
                name,
                len(options),
                best,
                len(top),
                len(four),
                len(near),
                sum(r.matches == 5 for r in options),
                sum(r.rename({}) == observed for r in top),
                ";".join(r.code() for r in top),
            )
        )
        if not mask[0] or not (mask[1] and mask[2]):
            continue
        for table in all_letters:
            label = first(x).translate(table)
            distance = inversions(incoming, keep(label, set(before)))
            for threshold, valid in [("any", options), ("four", four), ("close", near)]:
                codes = [r.rename(table) for r in valid]
                true = observed in codes

                def missing(c, codes=codes):
                    visible = set(observed) - {(c, y.index(c))}
                    filtered = [item for item in codes if visible <= set(item)]
                    return int(filtered == [observed])

                subsets.append(
                    (
                        label,
                        distance,
                        int(label == first(x)),
                        name,
                        threshold,
                        len(codes),
                        sum({c for c, _ in p} == set("AEM") for p in codes),
                        int(true),
                        *(missing(c) for c in "AEM"),
                    )
                )
    return family, subsets


def analyze(base, folder):
    raw, _, _ = sources(base)
    rows = list(assignments(raw))
    family, subsets = matches(raw, rows)
    folder.mkdir(parents=True, exist_ok=True)
    save(folder / "alignment.tsv", family)
    save(folder / "recover.tsv", subsets)
    save(
        folder / "choices.tsv",
        [
            ("code", "order", "width", "adjacent", "skip", "full", "restricted", "exact", "close", "shifts"),
            *(
                (
                    r.code(),
                    r.order,
                    int(r.width),
                    int(r.one),
                    int(r.two),
                    int(r.full),
                    int(r.restricted),
                    r.matches,
                    int(r.close),
                    ",".join(map(str, r.shifts)),
                )
                for r in rows
                if r.matches >= 4 or r.width and r.one and r.two
            ),
        ],
    )


if __name__ == "__main__":
    analyze(Path(sys.argv[1]), Path(sys.argv[2]))
