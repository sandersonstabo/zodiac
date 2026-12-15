from collections import Counter, defaultdict
from itertools import permutations, product
from math import prod
from pathlib import Path

from src.infill.constraints import raw
from .copy import Grid, convolve


def letters(n):
    text = (Path("data/solutions") / f"z{n}.txt").read_text()
    result = "".join(c for c in text if "A" <= c <= "Z")
    if len(result) != n:
        raise ValueError("Unexpected reading length")
    return result


def keyed(signs, text):
    result = {}
    for sign, value in zip(signs, text, strict=True):
        if result.setdefault(sign, value) != value:
            raise ValueError("Ambiguous homophone")
    return result


def groups(signs, text):
    result = defaultdict(list)
    for sign, value in zip(signs, text, strict=True):
        result[value].append(sign)
    return result


def reassign(signs, text):
    slots = groups(signs, text)
    assignments = [sorted(set(permutations(v))) for v in slots.values()]
    for chosen in product(*assignments):
        available = {c: iter(row) for c, row in zip(slots, chosen, strict=True)}
        yield "".join(next(available[c]) for c in text)


def candidates(body, key, plain, size, width, aligned):
    wanted = defaultdict(list)
    for i in range(len(plain) + 1 - size):
        wanted[plain[i:i+size]].append(i)
    result = set()
    for j in range(len(body) + 1 - size):
        piece = body[j:j+size]
        for i in wanted["".join(key[c] for c in piece)]:
            if not aligned or (j - len(body) - i) % width == 0:
                result.add((i, piece))
    return sorted(result)


def independent(grid, offset, options, required):
    result = Counter({0: 1})
    for i, available in enumerate(options):
        weights = Counter()
        for c, n in available.items():
            if i not in required or required[i] == c:
                weights[int(c in grid.columns[(offset+i) % len(grid.columns)])] += n
        result = convolve(result, weights)
    return result


def at_least_one(grid, offset, options, runs):
    if len(runs) > 20:
        raise ValueError("Too many intersecting run conditions")
    answer = Counter()
    for mask in range(1, 1 << len(runs)):
        rules = [(i + j, c) for k, (i, s) in enumerate(runs) if mask & (1 << k)
                 for j, c in enumerate(s)]
        required = dict(rules)
        if any(required[i] != c for i, c in rules):
            continue
        part = independent(grid, offset, options, required)
        if mask.bit_count() % 2:
            answer.update(part)
        else:
            answer.subtract(part)
    return +answer


def counts(at, ref, fixed, label, threshold):
    overall = sum(ref.values())
    columns = sum(v for i, v in ref.items() if i >= threshold)
    block = sum(fixed.values())
    together = sum(v for i, v in fixed.items() if i >= threshold)
    print(label, at, overall, columns, block, together, *(f"{v/overall:.10g}" for v in
          (columns, block, together)), f"{together/block:.10g}", sep="\t")


def tail():
    signs = raw(408)
    decoded = letters(408)
    body, suffix = signs[:390], signs[390:]
    key = keyed(body, decoded[:390])
    plain = "".join(key[c] for c in suffix)
    if plain != decoded[390:]:
        raise ValueError("Unexpected tail")
    grid = Grid.of(body)
    width = len(grid.columns)
    pools = groups(body, decoded[:390])
    threshold = grid.matches(suffix, len(body))
    size = grid.longest(suffix, len(body))
    print("model", "aligned", "total", "columns", "block", "joint", "p_columns", "p_block",
          "p_joint", "p_columns_given_block", sep="\t")
    for aligned in [True, False]:
        runs = candidates(body, key, plain, size, width, aligned)
        for label, bags in (("uniform", [Counter(set(pools[c])) for c in plain]),
                            ("body", [Counter(pools[c]) for c in plain])):
            ref = independent(grid, len(body), bags, {})
            if prod(sum(d.values()) for d in bags) != sum(ref.values()):
                raise ArithmeticError("Missing homophone choices")
            fixed = at_least_one(grid, len(body), bags, runs)
            counts(int(aligned), ref, fixed, label, threshold)
        all_tails = Counter()
        hits = Counter()
        for word in reassign(suffix, plain):
            n = grid.matches(word, len(body))
            all_tails[n] += 1
            if any(word.startswith(piece, i) for i, piece in runs):
                hits[n] += 1
        counts(int(aligned), all_tails, hits, "fixed", threshold)


def disagreements(signs, text):
    labels = groups(text, signs)
    return sum(len(v) - max(Counter(v).values()) for v in labels.values())


def alignment():
    x = raw(13)
    print("source", "start", "text", "A", "N", "circle", "M", "cost", sep="\t")
    for source, start, text in [("tail", 391, letters(408)[390:]), ("z408", 1, letters(408)[:390]),
                                ("z340", 1, letters(340))]:
        for i in range(len(text) - len(x) + 1):
            word = text[i:i+len(x)]
            streams = groups(word, x)
            print(source, i + start, word, *("".join(streams[c]) for c in "AN0M"),
                  disagreements(x, word), sep="\t")


if __name__ == "__main__":
    tail()
