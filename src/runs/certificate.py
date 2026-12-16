import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

from catalog import variants, write
from copied import letters
from flips import observed, select
from transfer import routes
from wheels import strict
from whole import repeated, terms
from whole import variants as corrected


def compact(pairs, phrases):
    paired = {j for p in pairs for j in p}
    for phrase in phrases:
        s = phrase.replace(" ", "")
        for word, operation, site in corrected(s, pairs):
            if operation in ("extra", "changed") and site - 1 not in paired:
                word = word[: site - 1] + " " + word[site:]
            yield word


def blockers(paths, u):
    choices = {}
    for a, b in combinations(dict.fromkeys(u), 2):
        if not all(not strict(x, u, [a + b]) for x in paths):
            continue
        for s, t in ((a, b), (b, a)):
            if all(any(s + s in "".join(c for c in row if c in (s, t)) for row in (x, u)) for x in paths):
                choices[u.index(s), u.index(t)] = s + t
                break
    return choices


def greedy(clauses):
    remain = set(clauses)
    chosen = []
    while remain:
        weights = Counter(atom for members in remain for atom in members)
        if not weights:
            raise ValueError("Uncovered reading")
        selected = min(weights, key=lambda a: (-weights[a], a))
        chosen.append(selected)
        remain = {c for c in remain if selected not in c}
    return "".join(chosen)


def challenge(paths, u, words):
    tests = blockers(paths, u)
    cases = set()
    pending = []
    order = "".join(s for s in u if s in "k[z")
    for v in sorted(words):
        group = frozenset(pair for (i, j), pair in tests.items() if v[i] == v[j])
        if group:
            cases.add(group)
            continue
        k = letters(u, v)
        if k is None:
            raise ValueError("Inconsistent reading")
        fork = order == "k[z" and k["k"] == k["["] == k["z"]
        pending.append((u, v, int(fork)))
    return greedy(cases), pending


def certify(data, out):
    _, x, y = next(variants(data / "raw"))
    order = observed(data)
    paths = (x, select(x, [i for i in order if i < 13]))
    cache = {}
    rows = []
    pending = []
    for u in sorted(routes(order, y)):
        p = repeated(u)
        if p not in cache:
            cache[p] = set(compact(p, terms()))
        a, b = challenge(paths, u, cache[p])
        rows.append((u, a))
        pending.extend(b)
    out.mkdir(exist_ok=True, parents=True)
    write(out / "certificate.tsv", "route blockers", rows)
    write(out / "fork.tsv", "route partial triple", pending)


if __name__ == "__main__":
    certify(*map(Path, sys.argv[1:]))
