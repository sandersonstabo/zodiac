import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from string import ascii_uppercase

from catalog import write
from floating import Board, modes
from grammar import expressions


def terms(width=32):
    for a, d, link in product(expressions(0), expressions(1), ("AND", "PLUS")):
        if abs(len(a.text + d.text + link) - width) <= 1:
            yield f"{a.phrase} {link} {d.phrase}"
            yield f"{d.phrase} {link} {a.phrase}"


def problems(s, pairs):
    return [(i, j) for i, j in pairs if s[i] != s[j]]


def variants(text, pairs, width=32):
    sites = {i: j for a, b in pairs for i, j in ((a, b), (b, a))}
    if len(text) == width - 1:
        for i in range(width):
            base = text[:i] + "?" + text[i:]
            if any(i not in p for p in problems(base, pairs)):
                continue
            for c in base[sites[i]] if i in sites else ascii_uppercase:
                if i and text[i - 1] == c:
                    continue
                yield base.replace("?", c), "extra", i + 1
        return
    if len(text) == width + 1:
        for i, c in enumerate(text):
            if i and text[i - 1] == c:
                continue
            w = text[:i] + text[i + 1 :]
            if not problems(w, pairs):
                yield w, "missing", i + 1
        return
    if len(text) != width:
        raise ValueError(f"Expected at most one edit to reach {width} letters")
    bad = problems(text, pairs)
    if not bad:
        yield text, "exact", 0
        for i, c in enumerate(text):
            if i in sites:
                continue
            for d in ascii_uppercase:
                if c != d:
                    yield text[:i] + d + text[i + 1 :], "changed", i + 1
    if len(bad) == 1:
        for i in bad[0]:
            yield text[:i] + text[sites[i]] + text[i + 1 :], "changed", i + 1
    for i in range(width - 1):
        if text[i] == text[i + 1]:
            continue
        w = text[:i] + text[i + 1] + text[i] + text[i + 2 :]
        if not problems(w, pairs):
            yield w, "swap", i + 1


def opening(board, y):
    fixed = board.pin(enumerate(y))
    if fixed is None:
        return "-"
    code = "AENz0K0M0[NAM"
    return "".join(fixed.get(c, "?") for c in code)


def repeated(signs):
    return tuple((signs.index(c), signs.rindex(c)) for c, n in Counter(signs).items() if n == 2)


def collect(data, out):
    boards = {m: Board.load(data, m) for m in modes}
    pairs = repeated(boards["Y"].long)
    cells = {n + 1 for p in pairs for n in p}
    labels = defaultdict(list)
    sources = {}
    for phrase in terms():
        text = phrase.replace(" ", "")
        if text in sources:
            raise ValueError("Ambiguous normalized wording")
        sources[text] = phrase
        for w, kind, i in variants(text, pairs):
            affected = {i, i + 1} if kind == "swap" else {i}
            labels[w].append((phrase, kind, i, int(not cells.isdisjoint(affected))))
    out.mkdir(exist_ok=True, parents=True)
    write(out / "phrases.tsv", "text phrase", sorted(sources.items()))
    write(
        out / "edits.tsv",
        "y phrase operation position endpoint",
        ((y, *rec) for y in sorted(labels) for rec in sorted(labels[y])),
    )

    def results():
        for y in sorted(labels):
            for mode, board in boards.items():
                pinned = board.pin(enumerate(y))
                if pinned is not None:
                    yield y, mode, opening(board, y) if mode != "Y" else "-", *board.counts(pinned)

    write(out / "results.tsv", "y mode x zero one two three", results())


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path(sys.argv[2]))
