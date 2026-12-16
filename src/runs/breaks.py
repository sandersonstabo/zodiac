from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import pairwise

from wheels import measure, restrict


def join(symbols, outgoing, incoming, weights):
    remaining = set(symbols)
    score = sum(weights[a, b] for a, b in outgoing.items())
    pieces = []
    for start in symbols:
        if start in incoming:
            continue
        segment = ""
        current = start
        while current is not None:
            remaining.remove(current)
            segment += current
            current = outgoing.get(current)
        pieces.append(segment)
    while remaining:
        a = min(remaining)
        cycle = ""
        while a in remaining:
            remaining.remove(a)
            cycle += a
            a = outgoing[a]
        if len(cycle) < len(symbols):
            penalty, index = min((weights[incoming[c], c], j) for j, c in enumerate(cycle))
            cycle = cycle[index:] + cycle[:index]
            score -= penalty
        pieces.append(cycle)
    return score, "".join(pieces)


@cache
def circle(symbols, fragments):
    if len(symbols) <= 1:
        return measure(symbols, fragments)
    weights = Counter(pair for text in fragments for pair in pairwise(text))
    edges = tuple((a, b) for a, b in weights if a != b)

    @cache
    def visit(mask):
        after = {}
        before = {}
        live = mask
        while live:
            bit = live & -live
            live -= bit
            a, b = edges[bit.bit_length() - 1]
            for seen, c in ((after, a), (before, b)):
                if c in seen:
                    return max(visit(mask ^ bit), visit(mask ^ seen[c]))
                seen[c] = bit
        return join(
            symbols,
            {a: edges[bit.bit_length() - 1][1] for a, bit in after.items()},
            {b: edges[bit.bit_length() - 1][0] for b, bit in before.items()},
            weights,
        )

    kept, order = visit((1 << len(edges)) - 1)
    visit.cache_clear()
    value = measure(order, fragments)
    if value.breaks != weights.total() - kept:
        raise ArithmeticError("Inconsistent path cover")
    return value


@dataclass(frozen=True, order=True)
class Completion:
    cost: int
    classes: tuple
    first: tuple
    second: tuple

    def extend(self, q):
        return Completion(
            self.cost + q.cost, self.classes + q.classes, self.first + q.first, self.second + q.second
        )


@cache
def group_cost(x, y, group, separate):
    a, b = restrict(group, x), restrict(group, y)
    if separate:
        s, t = circle(group, (a,)), circle(group, (b,))
        return Completion(s.breaks + t.breaks, (group,), (s.order,), (t.order,))
    q = circle(group, (a, b))
    return Completion(q.breaks, (group,), (q.order,), ())


@cache
def minimum(x, y, active, separate):
    if not active:
        return Completion(0, (), (), ())
    first, *rest = active
    winner = group_cost(x, y, first, separate).extend(minimum(x, y, tuple(rest), separate))
    for mask in range(1, 1 << len(rest)):
        merged = "".join(sorted(first + "".join(g for i, g in enumerate(rest) if mask >> i & 1)))
        untouched = tuple(g for i, g in enumerate(rest) if not mask >> i & 1)
        tail = minimum(x, y, untouched, separate)
        if tail.cost + 1 >= winner.cost:
            continue
        candidate = group_cost(x, y, merged, separate).extend(tail)
        if candidate.cost < winner.cost:
            winner = candidate
    return winner


def complete(x, y, classes, separate=False):
    active = []
    fixed = Completion(0, (), (), ())
    for g in classes:
        trial = group_cost(x, y, g, separate)
        if trial.cost:
            active.append(g)
        else:
            fixed = fixed.extend(trial)
    return minimum(x, y, tuple(active), separate).extend(fixed)
