import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from enum import Enum
from itertools import product
from math import comb, factorial
from pathlib import Path
from string import ascii_uppercase

from catalog import write


class Rule(Enum):
    KEYS = "keys"
    LINE = "line"
    RING = "ring"
    SELF = "self"


layout = ("QWERTYUIOP", "ASDFGHJKL", "ZXCVBNM")
positions = {c: (i, 4 * j + (0, 1, 3)[i]) for i, row in enumerate(layout) for j, c in enumerate(row)}
letters = set(ascii_uppercase + "bcdefjklpqrty")


def near(rule, c, a):
    i, x = positions[c]
    j, y = positions[a]
    distance = abs(ord(a) - ord(c))
    match rule:
        case Rule.KEYS:
            return i == j and abs(x - y) == 4 or abs(i - j) == 1 and abs(x - y) < 4
        case Rule.LINE:
            return distance == 1
        case Rule.RING:
            return distance in (1, 25)
        case Rule.SELF:
            return c == a


def key(path):
    pairs = [tuple(line.split("\t")) for line in path.read_text().splitlines()]
    if any(len(p) != 2 or len(p[0]) != 1 or p[1] not in positions for p in pairs):
        raise ValueError("Expected sign and letter pairs")
    output = dict(pairs)
    if len(output) != len(pairs) or any(s.isalpha() and s != "z" and s not in letters for s in output):
        raise ValueError("Unexpected or duplicate letter identifier")
    return output


@dataclass(frozen=True)
class Board:
    signs: tuple[str, ...]
    pool: tuple[str, ...]
    rows: tuple[tuple[str, ...], ...]
    hits: tuple[str, ...]


def board(data, rule, upper, condition):
    def rank(c):
        a = c.upper()
        return positions[a][1] if rule == Rule.KEYS else ord(a)

    signs = tuple(sorted((s for s in data if s in (ascii_uppercase if upper else letters)), key=rank))
    pool = tuple(data[s] for s in (signs if condition else data))
    rows = tuple(tuple(a for a in sorted(set(pool)) if near(rule, s.upper(), a)) for s in signs)
    return Board(signs, pool, rows, tuple(s for s, t in zip(signs, rows, strict=True) if data[s] in t))


def rooks(pool, rows):
    counts = Counter(pool)
    last = {a: j for j, row in enumerate(rows) for a in row}
    if len(rows) > len(pool) or any(len(set(row)) != len(row) for row in rows) or not set(last) <= counts.keys():
        raise ValueError("Invalid board")
    current = {((), 0): 1}
    previous = ()
    for j, row in enumerate(rows):
        live = tuple(sorted(set(previous) | set(row)))
        prior = tuple(previous.index(a) if a in previous else None for a in live)
        active = tuple(i for i, a in enumerate(live) if last[a] > j)
        bucket = {i: s for s, i in enumerate(active)}
        choices = tuple((live.index(a), counts[a]) for a in row)
        step = defaultdict(int)
        for (state, r), ways in current.items():
            used = tuple(0 if i is None else state[i] for i in prior)
            retain = tuple(used[i] for i in active)
            step[retain, r] += ways
            for i, k in choices:
                if k == used[i]:
                    continue
                updated = retain
                if i in bucket:
                    v = bucket[i]
                    updated = retain[:v] + (used[i] + 1,) + retain[v + 1 :]
                step[updated, r + 1] += ways * (k - used[i])
        current = step
        previous = tuple(live[i] for i in active)
    return tuple(current.get(((), j), 0) for j in range(len(rows) + 1))


def distribution(size, counts):
    moments = tuple(r * factorial(size - i) for i, r in enumerate(counts))
    ways = [0] * len(moments)
    for i in reversed(range(len(moments))):
        ways[i] = moments[i] - sum(comb(j, i) * ways[j] for j in range(i + 1, len(ways)))
    if min(ways) < 0 or sum(ways) != factorial(size):
        raise ValueError("Invalid moments")
    return ways, moments


def collect(source, out):
    out.mkdir(parents=True, exist_ok=True)
    summary, details = [], []
    for name in ("z408", "z340"):
        data = key(source / f"{name}-key.tsv")
        for rule, upper, condition in product(Rule, (False, True), (False, True)):
            b = board(data, rule, upper, condition)
            model = name, rule.value, ("capitals" if upper else "shapes"), ("fixed" if condition else "all")
            size = len(b.pool)
            hit = len(b.hits)
            weights = rooks(b.pool, b.rows)
            totals, moments = distribution(size, weights)
            favorable = sum(totals[hit:])
            prob = favorable / moments[0]
            summary.append(
                (
                    *model,
                    len(b.rows),
                    size,
                    hit,
                    " ".join(s + data[s] for s in b.hits) or "-",
                    weights[1],
                    f"{weights[1] / size:.6f}",
                    favorable,
                    moments[0],
                    f"{prob:.9f}",
                    f"{min(1, 16 * prob):.9f}",
                )
            )
            details.extend((*model, j, r, moments[j], totals[j]) for j, r in enumerate(weights))
    write(
        out / "summary.tsv",
        "source rule signs pool tested n hit pairs edges mean favorable total upper adjusted",
        summary,
    )
    write(out / "distribution.tsv", "source rule signs pool j rooks moment count", details)


if __name__ == "__main__":
    collect(*map(Path, sys.argv[1:]))
