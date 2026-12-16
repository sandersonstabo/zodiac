import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import combinations
from pathlib import Path
from string import ascii_uppercase

from catalog import variants, write
from profiles import key_counts
from wheels import strict


def category(a, b):
    return a if a == b else -min(a, b, 2)


def choices(first, second):
    pools = defaultdict(str)
    for a in ascii_uppercase:
        size = category(first[a], second[a])
        if size:
            pools[size] += a
    return dict(pools)


def skeletons(pools, at):
    stock = {b: len(s) for b, s in pools.items()}

    def step(i, letters, weight):
        if i == len(at):
            yield letters, weight
            return
        for b, factor in stock.items():
            if abs(b) < at[i] or not factor:
                continue
            index = len(pools[b]) - factor
            stock[b] -= 1
            yield from step(i + 1, letters + pools[b][index], weight * factor)
            stock[b] += 1

    yield from step(0, "", 1)


def cyclic(text, wheel):
    seq = "".join(c for c in text if c in wheel)
    n = len(wheel)
    return set(seq) == set(wheel) and len(set(seq[:n])) == n and seq[n:] == seq[:-n]


@cache
def extras(y, fixed, options, n):
    if len(fixed) > n or n <= 0:
        return ()
    return tuple(set(add) for add in combinations(options, n - len(fixed)) if cyclic(y, fixed + "".join(add)))


@cache
def traverse(y, free, groups):
    options = [extras(y, g, free, n) for g, n in groups]
    if not all(options):
        return None
    order = sorted(range(len(groups)), key=lambda a: len(options[a]))

    def walk(i, taken):
        if i == len(order):
            return ()
        j = order[i]
        for use in options[j]:
            if not taken.isdisjoint(use):
                continue
            more = walk(i + 1, taken | use)
            if more is not None:
                return ((j, "".join(sorted(use))), *more)
        return None

    fill = walk(0, set())
    return tuple(a for _, a in sorted(fill)) if fill is not None else None


@dataclass(frozen=True)
class Layout:
    x: str
    y: str
    size: int

    @property
    def short(self):
        return "".join(dict.fromkeys(self.x))

    @property
    def repeated(self):
        return "".join(s for s, n in Counter(self.y).items() if n > 1)

    def bind(self, text):
        key = dict(zip(self.short, text, strict=True))
        for a, b in zip(self.x[: self.size], self.y[25 : 25 + self.size], strict=True):
            if key.setdefault(b, key[a]) != key[a]:
                raise ValueError("Inconsistent alignment")
        return key

    def verify(self, key, first, second):
        if set(key) != set(self.x + self.y) or len({key[c] for c in self.x}) != len(self.short):
            return False

        def read(t):
            return "".join(map(key.get, t))

        if read(self.x[: self.size]) != read(self.y[25 : 25 + self.size]):
            return False
        counts = Counter(key.values())
        for table in (first, second):
            if counts - table:
                return False
            for a, n in counts.items():
                observed = "".join(c for c, l in key.items() if l == a)
                fresh = "".join(chr(256 + i) for i in range(table[a] - n))
                if not strict(self.short, self.y, [observed + fresh]):
                    return False
        return True

    def finish(self, anchor, first, second):
        letters = sorted({anchor[s] for s in self.repeated})
        if any(first[a] != second[a] for a in letters):
            return None
        groups = tuple(("".join(sorted(s for s, l in anchor.items() if l == a)), first[a]) for a in letters)
        free = "".join(sorted(set(self.y) - anchor.keys()))
        extra = traverse(self.y, free, groups)
        if extra is None:
            return None
        key = anchor.copy()
        key.update((s, a) for a, symbols in zip(letters, extra, strict=True) for s in symbols)
        counts = Counter(key.values())
        common = first & second
        if counts - common:
            return None
        stock = iter((common - counts).elements())
        for s in free:
            if s not in key:
                key[s] = next(stock)
        return key


def check_assignment(layout, key, first, second):
    if not layout.verify(key, first, second):
        raise ArithmeticError("Invalid completed cycles")
    return "".join(map(key.get, layout.x)), "".join(map(key.get, layout.y))


def records(layout, profiles):
    first, second = profiles
    pools = choices(first, second)
    code = {a: b for b, ls in pools.items() for a in ls}
    common = first & second
    if sum(common.values()) < len(set(layout.x + layout.y)):
        raise ValueError("Sparse inventory")
    d = layout.bind(layout.short)
    demand = Counter(d.values())
    minimum = [demand[c] for c in layout.short]

    def readings(text):
        anchor = layout.bind(text)
        available = [a for a in sorted(common) if code[a] > 0]
        if any(code[anchor[s]] < 0 for s in layout.repeated if s in anchor):
            return
        free = [s for s in layout.repeated if s not in anchor]
        if len(free) != 2:
            raise ValueError("Unexpected repeats")
        for a in available:
            if a in text and code[a] <= demand[layout.short[text.index(a)]]:
                continue
            for b in available:
                if b in text and code[b] <= demand[layout.short[text.index(b)]]:
                    continue
                instance = anchor | dict(zip(free, (a, b), strict=True))
                key = layout.finish(instance, first, second)
                if key is not None:
                    yield a, b, key

    for text, count in skeletons(pools, minimum):
        candidates = defaultdict(set)
        sample = None
        for a, b, key in readings(text):
            candidates[b].add(a)
            sample = key
        n = len(candidates)
        m = sum(map(len, candidates.values()))
        same = sum(text[0] in s for s in candidates.values())
        read = check_assignment(layout, sample, first, second) if sample else ("-", "-")
        yield (
            "".join(str(code[c]) if code[c] > 0 else ("s" if code[c] == -1 else "d") for c in text),
            count,
            n,
            m,
            same,
            *read,
        )


def collect(data, dest):
    _, x, y = next(variants(data / "raw"))
    originals = [key_counts(data / "solutions" / f"z{n}-key.tsv") for n in (408, 340)]
    detail = []
    totals = Counter()
    for pad in (0, 1):
        profiles = [p | Counter({a: pad for a in ascii_uppercase}) for p in originals]
        for n in (5, 6):
            layout = Layout(x, y, n)
            if layout.repeated != "C9O" or [s for s in layout.repeated if s not in layout.bind(layout.short)] != [
                "9",
                "O",
            ]:
                raise ValueError("Unexpected order")
            for row in records(layout, profiles):
                pattern, count, o, pairs, same, *_ = row
                totals[pad, n, pattern[0], o, pairs, same] += count
                detail.append((pad, n, *row))
    dest.mkdir(parents=True, exist_ok=True)
    write(dest / "assignments.tsv", "pad length pattern count options_O pairs shared_C9 X Y", detail)
    write(
        dest / "assignment-counts.tsv",
        "pad length first options_O pairs shared_C9 count",
        ((*k, v) for k, v in sorted(totals.items())),
    )


if __name__ == "__main__":
    collect(*(Path(p) for p in sys.argv[1:]))
