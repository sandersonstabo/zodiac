import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from subprocess import run

from catalog import variants, write
from combined import forms
from flips import indexes, omit
from ranking import read
from templates import final, panels
from transfer import primary

actions = ["same", "drop", "replace", "insert", "swap"]
focus = (
    "SEVENTYTWOINCHESPLUSEIGHTRADIANS",
    "SEVENTYFOURINCHESANDEIGHTRADIANS",
    "SEVENTYTWOINCHESANDEIGHTRADIANS",
    "NINETYINCHESANDAQUARTEROFARADIAN",
)
modes = ("y", "printed", "projected", "both")


@dataclass(frozen=True)
class Arrangement:
    flags: str
    observed: int
    short: str
    tape: str
    grid: tuple[int, ...]
    roles: tuple[str, ...]


def layouts(x, y):
    for flags, observed, short, items in panels(x, y):
        order = indexes(final, [c == "1" for c in flags])
        for tape, holes in sorted(items.items()):
            grids = {omit(order, h) for h in holes}
            if len(grids) != 1:
                raise ValueError("Ambiguous position")
            yield Arrangement(
                flags, observed, short, tape, grids.pop(), tuple(primary[h] for h in holes if h in primary)
            )


def prepare(folder, x, trials):
    folder.mkdir(parents=True, exist_ok=True)
    words = defaultdict(list)
    with (folder / "forms.txt").open("w") as f:
        for a, b, link, turn in forms(32):
            w = a.text + link + b.text
            words[len(w)].append((w, turn))
            print(w, file=f)
    with (folder / "routes.txt").open("w") as f:
        for t in trials:
            print(x, t.short, t.tape, file=f)
    return words


class Summary:
    def __init__(self):
        self.actions = Counter()
        self.words = set()
        self.sites = set()
        self.swaps = set()

    def add(self, action, word, grid, site):
        self.actions[action] += 1
        self.words.add(word)
        if action in {"drop", "replace"}:
            self.sites.add(grid[site - 1])
        elif action == "swap":
            self.swaps.update(grid[site - 1 : site + 1])

    def row(self, y):
        letters = "".join(sorted({y[i] for i in self.sites}))

        def show(locations):
            return ",".join(str(i + 1) for i in sorted(locations)) or "-"

        unique = (
            bool(letters)
            and len(letters) == 1
            and not (self.swaps or self.actions["same"] or self.actions["insert"])
        )
        return (
            self.actions.total(),
            len(self.words),
            *(self.actions[k] for k in actions),
            letters or "-",
            show(self.sites),
            show(self.swaps),
            int(unique),
            *(int(w in self.words) for w in focus),
        )


def evaluate(trials, y, words, stream, previous):
    summaries = {}
    counts = {}
    histories = Counter()
    for i, t in enumerate(trials):
        r, functional, n = map(int, next(stream).split())
        if r != i:
            raise ValueError("Missing order")
        scores = [0, 0, 0]
        domains = ("all", *t.roles, *(["primary"] if t.roles else []))
        for domain, turn, seen, mode in product(domains, (0, 1), (0, 1), modes):
            summaries.setdefault((t.flags, t.observed, domain, turn, seen, mode), Summary())
        for _ in range(n):
            p, action, site, glyph, a, b = next(stream).split()
            pos = int(site)
            w, small = words[32 + (action == "insert") - (action == "drop")][int(p)]
            printed = a == "1"
            projected = b == "1"
            both = printed and projected
            scores[0] += printed
            scores[1] += projected
            scores[2] += both
            if t.observed and (printed or projected):
                histories[t.tape, action, site, glyph, w, a, b] += 1
            for valid, mode in zip((True, printed, projected, both), modes, strict=True):
                if not valid:
                    continue
                for scope in domains:
                    for turn in range(1 + small):
                        for seen in range(1 + (glyph != "~")):
                            summaries[t.flags, t.observed, scope, turn, seen, mode].add(action, w, t.grid, pos)
        if t.observed:
            counts[t.tape] = (functional, n, *scores)
    old = {r["route"]: tuple(int(r[c]) for c in ("functional", *modes)) for r in read(previous / "summary.tsv")}
    original = Counter(
        (
            r["route"],
            r["action"],
            r["position"],
            r["glyph"],
            r["phrase"].replace(" ", ""),
            r["printed"],
            r["projected"],
        )
        for r in read(previous / "readings.tsv")
    )
    if next(stream, None) is not None or counts != old or histories != original:
        raise ValueError("Comparison with Python failed")
    return ((*key, *t.row(y)) for key, t in sorted(summaries.items()))


def compare(data, previous, build, out):
    _, x, y = next(variants(data / "raw"))
    trials = list(layouts(x, y))
    folder = build / "panels"
    words = prepare(folder, x, trials)
    run([build / "attestation_panels", folder], check=True)
    out.mkdir(parents=True, exist_ok=True)
    with (folder / "trials.tsv").open() as f:
        rows = evaluate(trials, y, words, f, previous)
        write(
            out / "control.tsv",
            "flags observed scope turn seen mode histories words same drop replace insert swap signs sites swapped isolated plus four reduced ninety",
            rows,
        )


if __name__ == "__main__":
    compare(*map(Path, sys.argv[1:]))
