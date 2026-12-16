import sys
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from pathlib import Path

from catalog import variants as signs
from catalog import write
from copied import conflicts, letters
from flips import historic, indexes, select
from transfer import pool, routes
from whole import repeated, terms

final = ["LIFE", "WILL", "BE", "AN", "EASY", "ONE", "IN", "PARADICE", "DEATH"]


def panels(x, y):
    for subset in combinations(range(len(final)), sum(historic)):
        pattern = tuple(j in subset for j in range(len(final)))
        order = indexes(final, pattern)
        short = select(x, [i for i in order if i < len(x)])
        yield "".join(str(int(v)) for v in pattern), int(pattern == historic), short, routes(order, y)


def screen(task):
    pairs, codes, x, y = task
    forms = (t.replace(" ", "") for t in terms())
    entries = pool(forms, pairs)
    exact = {v for v, sources in entries.items() if any(e == "exact" for _, e, _ in sources)}
    passing = []
    for u, shorts in codes:
        for v in entries:
            k = letters(u, v)
            if k is None:
                raise ValueError("Broken site constraints")
            if conflicts("", u, k):
                continue
            standard = not conflicts(x, u, k)
            ink = not conflicts(x, y, k)
            for short in shorts:
                transferred = not conflicts(short, u, k)
                passing.append((u, short, v, int(v in exact), standard, transferred, ink))
    return len(entries), len(exact), {u for u, _ in codes}, passing


def result(data, out, workers):
    out.mkdir(parents=True, exist_ok=True)
    _, x, y = next(signs(data / "raw"))
    groups = list(panels(x, y))
    tasks = defaultdict(lambda: defaultdict(set))
    for _, _, short, representations in groups:
        for u in representations:
            tasks[repeated(u)][u].add(short)
    total = {}
    good = defaultdict(list)
    print(len(tasks), "layouts", flush=True)
    jobs = [(p, list(spots.items()), x, y) for p, spots in tasks.items()]
    with ProcessPoolExecutor(max_workers=workers) as executor:
        for i, (n, exact, realizations, records) in enumerate(executor.map(screen, jobs)):
            for u in realizations:
                total[u] = (n, exact)
            for u, short, *r in records:
                good[u, short].append(r)
            if (i + 1) % 50 == 0:
                print(i + 1, flush=True)
    summary = []
    witnesses = []
    for name, actual, short, representations in groups:
        n = sum(total[u][0] for u in representations)
        exact = sum(total[u][1] for u in representations)
        solved = defaultdict(list)
        for u, choices in representations.items():
            for v, original, standard, transferred, ink in good[u, short]:
                tests = {
                    "y": True,
                    "printedX": standard,
                    "projectedX": transferred,
                    "both": standard and transferred,
                    "robust": standard and transferred and ink,
                }
                for k, valid in tests.items():
                    if valid:
                        solved[k].append(v)
                if standard or transferred:
                    witnesses.append(
                        (
                            name,
                            actual,
                            short,
                            u,
                            len(choices),
                            v,
                            original,
                            int(standard),
                            int(transferred),
                            int(ink),
                        )
                    )
        summary.append(
            (
                name,
                actual,
                short,
                len(representations),
                n,
                exact,
                *(
                    a
                    for k in ("y", "printedX", "projectedX", "both", "robust")
                    for a in (len(solved[k]), len(set(solved[k])))
                ),
            )
        )
    write(
        out / "templates.tsv",
        "flags observed x routes cases exact y yWords printedX printedWords projectedX projectedWords both bothWords robust robustWords",
        summary,
    )
    write(out / "survivors.tsv", "flags observed x order gaps reading exact printedX projectedX ink", witnesses)


if __name__ == "__main__":
    result(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
