from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import pairwise


@dataclass(frozen=True, order=True)
class Cost:
    breaks: int
    skips: int
    order: str


@dataclass(frozen=True)
class Optima:
    by_breaks: Cost
    by_skips: Cost


def measure(order, fragments):
    edges = [edge for text in fragments for edge in pairwise(text)]
    positions = {c: j for j, c in enumerate(order)}
    if len(positions) != len(order) or not set("".join(fragments)) <= positions.keys():
        raise ValueError("Invalid wheel")
    skips = [(positions[v] - positions[u] - 1) % len(order) for u, v in edges]
    return Cost(sum(n != 0 for n in skips), sum(skips), order)


def select(options):
    return Optima(min(options), min(options, key=lambda c: (c.skips, c.breaks, c.order)))


@cache
def optimize(symbols, fragments):
    if not symbols or len(set(symbols)) != len(symbols) or not set("".join(fragments)) <= set(symbols):
        raise ValueError("Invalid group")
    edges = Counter(step for s in fragments for step in pairwise(s))
    count = edges.total()
    d = len(symbols)
    first = symbols[0]
    if d == 1 or count == 0:
        return select([measure(symbols, fragments)])
    balance = {u: sum(edges[v, u] - edges[u, v] for v in symbols) for u in symbols}
    fixed = d * sum(edges[u, u] for u in symbols) - count
    start = Cost(count, fixed, first)
    stage = {(1, first): Optima(start, start)}
    for rank in range(1, d):
        generated = {}
        for (mask, last), minima in stage.items():
            for j, nxt in enumerate(symbols):
                if mask & (1 << j):
                    continue
                delta = rank * balance[nxt] + d * sum(edges[nxt, c] for c in minima.by_breaks.order)
                choices = generated.setdefault((mask | (1 << j), nxt), [])
                for c in (minima.by_breaks, minima.by_skips):
                    choices.append(Cost(c.breaks - edges[last, nxt], c.skips + delta, c.order + nxt))
        stage = {state: select(choices) for state, choices in generated.items()}
    result = select(
        [
            Cost(c.breaks - edges[last, first], c.skips, c.order)
            for (_, last), best in stage.items()
            for c in (best.by_breaks, best.by_skips)
        ]
    )
    for c in (result.by_breaks, result.by_skips):
        if c != measure(c.order, fragments):
            raise ArithmeticError("Inconsistent optimal cycle")
    return result


def partitions(x, y, requirements):
    labels = {c: c for c in x + y}
    for i, j, n in requirements:
        if i < 0 or j < 0 or n < 1 or i + n > len(x) or j + n > len(y):
            raise ValueError("Run is outside the two texts")
        for a, b in zip(x[i : i + n], y[j : j + n], strict=True):
            u, v = labels[a], labels[b]
            if u != v:
                labels = {c: u if t == v else t for c, t in labels.items()}
    classes = {}
    for s, root in labels.items():
        classes[root] = classes.get(root, "") + s
    return tuple(classes.values())


def pack(x, y, classes):
    singles = []
    named = []
    for group in classes:
        if len(group) == 1 and group not in x and y.count(group) == 1:
            singles.append(group)
        else:
            named.append(group)
    if singles:
        named.append("".join(c for c in y if c in singles))
    if len(named) > 26:
        raise ValueError("No 26-letter witness by this construction")
    return tuple(named)


def restrict(group, text):
    return "".join(c for c in text if c in group)


def injective(x, classes):
    return all(len(set(group).intersection(x)) <= 1 for group in classes)


def choices(x, y, classes):
    for group in classes:
        if len(group) == 1:
            continue
        a, b = restrict(group, x), restrict(group, y)
        if not a and b == group:
            yield select([measure(group, (a, b))])
        else:
            yield optimize(group, (a, b))


def solution(x, y, classes):
    pair = list(choices(x, y, classes))
    return Optima(
        *(
            Cost(sum(c.breaks for c in items), sum(c.skips for c in items), ",".join(c.order for c in items))
            for items in ([q.by_breaks for q in pair], [q.by_skips for q in pair])
        )
    )


def readings(x, y, classes):
    key = {c: chr(65 + i) for i, group in enumerate(classes) for c in group}
    if len(key) != sum(map(len, classes)) or set(key) != set(x + y) or len(classes) > 26:
        raise ValueError("Invalid partition")
    return tuple("".join(key[c] for c in m) for m in (x, y))


def strict(x, y, classes):
    for group in classes:
        if len(group) == 1:
            continue
        after = {}
        before = {}
        for t in (x, y):
            for a, b in pairwise(restrict(group, t)):
                if after.setdefault(a, b) != b or before.setdefault(b, a) != a:
                    return False
        for start in group:
            c = start
            for n in range(1, len(group)):
                c = after.get(c)
                if c is None:
                    break
                if c == start:
                    return False
    return True
