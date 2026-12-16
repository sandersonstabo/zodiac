import sys
from collections import Counter
from pathlib import Path
from string import ascii_uppercase

from catalog import variants, write
from certificate import blockers, greedy
from combined import forms
from copied import conflicts, sources
from flips import observed, omit, select, shape
from transfer import primary, routes


def typed(glyph, x, y):
    if glyph == "-":
        return "-"
    if glyph in y:
        return "long"
    return "short" if glyph in x else "fresh"


def locations(action, index, grid):
    if action in {"same", "insert"}:
        return "-"
    if action == "swap":
        return ",".join(str(i + 1) for i in grid[index - 1 : index + 1])
    return str(grid[index - 1] + 1)


def extend(paths, y, key):
    if any(conflicts(x, y, key) for x in paths):
        return None
    private = [s for s in dict.fromkeys(paths[0]) if s not in key]
    available = [a for a in ascii_uppercase if a not in key.values()]
    if len(available) < len(private):
        raise ValueError("A separate key enumeration is needed")
    result = key | dict(zip(private, available))
    if any(conflicts(x, y, result) for x in paths):
        raise ValueError("Unverified extension")
    return result


def restrictions(paths, v, key, cache):
    if v not in cache:
        cache[v] = tuple(blockers(paths, v.replace("~", "")).values())
    return frozenset(ab for ab in cache[v] if key[ab[0]] == key[ab[1]] != key.get("~"))


def inspect(paths, y, u, grid, role, phrases):
    x, short = paths
    counts = Counter()
    rows = []
    cache = {}
    clauses = set()
    for edit, glyph, v, phrase, key in sources(x, u, phrases):
        if glyph in {"~", "-"}:
            r = restrictions(paths, v, key, cache)
            if r:
                clauses.add(r)
        counts["functional"] += 1
        if conflicts("", v, key):
            continue
        counts["y"] += 1
        valid = (not conflicts(x, v, key), not conflicts(short, v, key))
        if not any(valid):
            continue
        selected = tuple(t for f, t in zip(valid, paths, strict=True) if f)
        witness = extend(selected, v, key)
        if witness is None:
            raise ValueError("No extension")
        counts["printed"] += valid[0]
        counts["projected"] += valid[1]
        counts["both"] += all(valid)
        rows.append(
            (
                role,
                u,
                edit.action,
                edit.site,
                locations(edit.action, edit.site, grid),
                glyph,
                typed(glyph, x, y),
                v,
                phrase,
                int(phrases[phrase]),
                *(int(b) for b in valid),
                shape(x, key),
                shape(short, key),
                "".join(witness[c] for c in x),
            )
        )
    return [counts[k] for k in ("functional", "y", "printed", "projected", "both")], rows, greedy(clauses)


def collect(data, out):
    _, x, y = next(variants(data / "raw"))
    order = observed(data)
    short = select(x, [i for i in order if i < len(x)])
    phrases = {f"{a.phrase} {link} {b.phrase}": ok for a, b, link, ok in forms(32)}
    summary = []
    cases = []
    proof = []
    for u, gaps in sorted(routes(order, y).items()):
        role = ",".join(primary[g] for g in gaps if g in primary) or "-"
        grids = {tuple(omit(order, g)) for g in gaps}
        if len(grids) != 1:
            raise ValueError("Ambiguous site correspondence")
        counts, survivors, pairs = inspect((x, short), y, u, grids.pop(), role, phrases)
        proof.append((u, pairs))
        summary.append((role, u, len(gaps), *counts))
        cases.extend(survivors)
    out.mkdir(parents=True, exist_ok=True)
    write(
        out / "language.tsv",
        "index x original corrected reading",
        ((i, short, r[1], r[7], r[8].replace(" ", "")) for i, r in enumerate(cases, 1)),
    )
    write(out / "certificate.tsv", "route blockers", proof)
    write(out / "summary.tsv", "role route gaps functional y printed projected both", summary)
    write(
        out / "readings.tsv",
        "role route action position printedSite glyph source corrected phrase turn printed projected mask short witness",
        cases,
    )


if __name__ == "__main__":
    collect(*map(Path, sys.argv[1:]))
