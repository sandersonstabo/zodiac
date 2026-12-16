from collections import Counter
from dataclasses import dataclass
from functools import cache, lru_cache
from itertools import product
from math import comb
from string import ascii_uppercase

from assignments import Layout, check_assignment
from catalog import variants
from profiles import key_counts


@cache
def ordinary(stock, positions):
    if not positions:
        return 1
    if not stock or positions < 0 or sum(stock) < positions:
        return 0
    return sum(
        comb(positions, k) * ordinary(stock[1:], positions - k) for k in range(min(stock[0], positions) + 1)
    )


@lru_cache(400000)
def allocate(eligible, used, twos, ones, positions):
    if len(eligible) < twos + ones or sum(eligible) + sum(used) < 2 * twos + ones + positions:
        return 0
    if not twos and not ones:
        return ordinary(tuple(sorted(eligible + used)), positions)
    demand = 2 if twos else 1
    total = 0
    for cap, m in Counter(eligible).items():
        if cap < demand:
            continue
        remain = list(eligible)
        remain.remove(cap)
        new = tuple(sorted(used + (cap - demand,))) if cap > demand else used
        total += m * allocate(tuple(remain), new, twos - (demand == 2), ones - (demand == 1), positions)
    return total


def draws(slots, taken, demand, positions):
    ready = tuple(sorted(n for c, n in slots.items() if n and c not in taken))
    used = tuple(sorted(n for c, n in slots.items() if n and c in taken))
    return allocate(ready, used, demand.count(2), demand.count(1), positions)


def reach(places):
    return 1 if 5 < places < 13 else 2 if 0 < places < 25 else 3


@dataclass(frozen=True)
class Branch:
    count: int
    fixed: dict
    tiers: dict
    short: dict
    missing: tuple
    stock: Counter
    taken: set
    free: tuple

    def realize(self):
        key = self.fixed.copy()
        pending = list(self.free)
        for c, tier, n in self.missing:
            avail = [s for s in pending if self.tiers[s] <= tier]
            for s in avail[:n]:
                key[s] = c
                pending.remove(s)
        slots = self.stock.copy()
        taken = self.taken.copy()
        for s, d in sorted(self.short.items(), key=lambda p: -p[1]):
            choice = next(c for c in sorted(slots) if c not in taken and slots[c] >= d)
            key[s] = choice
            taken.add(choice)
            slots[choice] -= d
        for s, c in zip(pending, slots.elements()):
            key[s] = c
        return key


class Frame:
    def __init__(self, layout, first, second, links=""):
        self.layout = layout
        self.profiles = first, second
        self.common = first & second
        self.long = tuple(c for c in ascii_uppercase if first[c] == second[c] and first[c] > 1)
        self.closed = tuple(c for c in ascii_uppercase if first[c] == second[c] and first[c] > 0)
        self.names = layout.bind(layout.short)
        if set(links) - set("CLPW") or (links and layout.size):
            raise ValueError("Specify either the run length or the optional equalities")
        if links:
            if not layout.x:
                raise ValueError("Cross-text equalities require the short text")
            for s, t in zip(layout.y[25:31], layout.x[:6], strict=True):
                if s in links:
                    self.names[s] = t
        for s in layout.y:
            self.names.setdefault(s, s)
        self.cost = Counter(self.names.values())
        self.blocks = tuple(dict.fromkeys(self.names.values()))
        self.tiers = {
            s: reach(layout.y.index(s)) if (s in layout.y and self.cost[s] == 1) else 4 for s in self.blocks
        }
        self.first = self.names["C"]
        self.tiers[self.first] = 2
        self.local = tuple(s for s in self.blocks if s in layout.short)
        self.order = self.first + "9O"
        self.outer = tuple(s for s in self.blocks if s not in self.local and s not in self.order)
        if self.first not in "AC" or self.names["9"] != "9" or self.names["O"] != "O":
            raise ValueError("Unknown sign assignment")
        self.radices = {s: {c for c in self.common if self.common[c] >= self.cost[s]} for s in self.blocks}
        for s in self.order:
            self.radices[s].intersection_update(self.closed)

    @classmethod
    def load(cls, data, pad, n, links="", *, paired=True):
        _, x, y = next(variants(data / "raw"))
        if not paired and n:
            raise ValueError("A common run needs both texts")
        profiles = [
            key_counts(data / "solutions" / f"z{m}-key.tsv") | Counter({c: pad for c in ascii_uppercase})
            for m in (408, 340)
        ]
        return cls(Layout(x if paired else "", y, n), *profiles, links)

    def pin(self, letters):
        fixed = {}
        for i, c in letters:
            s = self.names[self.layout.y[i]]
            if c not in self.radices[s] or fixed.setdefault(s, c) != c:
                return None
        if len({fixed[s] for s in fixed if s in self.local}) != sum(s in self.local for s in fixed):
            return None
        return fixed

    def branches(self, fixed):
        if fixed is None:
            return
        has_first, has_nine, has_inner = (s in fixed for s in self.order)
        first_local = self.first in self.local
        left = (fixed[self.first],) if has_first else self.long if first_local else self.closed
        right = (fixed["9"],) if has_nine else self.closed
        inside = (fixed["O"],) if has_inner else self.closed
        if any(c not in self.radices[s] for s, c in fixed.items()):
            return
        pinned = {s: c for s, c in fixed.items() if s not in self.order}
        free = tuple(s for s in self.outer if s not in fixed)
        local = tuple(s for s in self.local if s != self.first and s not in fixed)
        xletters = [c for s, c in pinned.items() if s in self.local]
        taken = set(xletters)
        if len(taken) != len(xletters):
            return
        base = self.common.copy()
        for s, c in pinned.items():
            base[c] -= self.cost[s]
            if base[c] < 0:
                return
        for a, n, o in product(left, right, inside):
            if a == o or n == o or (first_local and a in taken):
                continue
            role = {o: 1, n: 3, a: 2}
            if any(c in role and self.tiers[s] > role[c] for s, c in pinned.items()):
                continue
            need = {a: base[a] - self.cost[self.first] - (n == a), o: base[o] - 1}
            if a != n:
                need[n] = base[n] - 1
            if min(need.values()) < 0:
                continue
            stock = Counter({c: t for c, t in base.items() if c not in need and t})

            def options(c, a=a, need=need, role=role):
                yield None
                if (c != a or not first_local) and c not in taken and need[c] > 0:
                    yield from (s for s in local if self.tiers[s] <= role[c])

            for so, sn, sa in product(options(o), options(n), (None,) if first_local or a == n else options(a)):
                if (so and so in (sn, sa)) or (sn and sn == sa):
                    continue
                assignment = pinned | {self.first: a, "O": o, "9": n}
                if so:
                    assignment[so] = o
                if sn:
                    assignment[sn] = n
                if sa:
                    assignment[sa] = a
                filled = {c for s, c in ((so, o), (sn, n), (sa, a)) if s}
                missing = tuple((c, role[c], need[c] - (c in filled)) for c in sorted(need, key=role.get))
                ways = 1
                prior = 0
                for c, tier, number in missing:
                    cap = sum(self.tiers[s] <= tier for s in free) - prior
                    if number > cap:
                        ways = 0
                        break
                    ways *= comb(cap, number)
                    prior += number
                if not ways:
                    continue
                short = {s: self.cost[s] for s in local if s not in assignment}
                ways *= draws(stock, taken, list(short.values()), len(free) - prior)
                if ways:
                    yield Branch(ways, assignment, self.tiers, short, missing, stock, taken, free)

    def read(self, branch):
        labels = branch.realize()
        key = {s: labels[name] for s, name in self.names.items()}
        x, y = check_assignment(self.layout, key, *self.profiles)
        for s, a in branch.fixed.items():
            if key[s] != a:
                raise ArithmeticError("Lost fixed letter")
        return x, y

    def summary(self, fixed):
        total = 0
        first = None
        for option in self.branches(fixed):
            if not total:
                first = option
            total += option.count
        return total, first
