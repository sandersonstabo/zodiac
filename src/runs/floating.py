import sys
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import combinations
from math import comb, perm, prod
from pathlib import Path
from string import ascii_uppercase

from assignments import Layout
from catalog import variants, write
from periods import placed, sequences

C = 1
NINE = 2
O = 4
LOCAL = 8
roles = (C, NINE, O)
modes = ("Y", "shared", "five", "six")


@cache
def inject(free, occupied, special):
    if not free:
        return 1
    m = free[0]
    count = (26 - occupied - len(special)) * inject(free[1:], occupied + 1, special)
    for i, t in enumerate(special):
        if not m & t:
            count += inject(free[1:], occupied + 1, special[:i] + special[i + 1 :])
    return count


@cache
def constrained(local, other, occupied, protected):
    if any(r & flag for r, flag in protected):
        return 0
    outer = prod((26 - sum(bool(r & m) for r, _ in protected)) ** n for m, n in other)
    special = tuple(r for r, b in protected if not b & LOCAL)
    return outer * inject(local, occupied, special)


@cache
def spectrum(local, other, occupied, chosen):
    moments = [0] * 4
    answer = [0] * 4
    n = len(chosen)
    for count in range(n + 1):
        moments[count] = sum(constrained(local, other, occupied, v) for v in combinations(chosen, count))
    for j in range(n, -1, -1):
        answer[n - j] = moments[j] - sum(comb(i, j) * answer[n - i] for i in range(j + 1, n + 1))
    if min(answer) < 0 or sum(answer) != moments[0]:
        raise ArithmeticError("Inconsistent inclusion-exclusion")
    return tuple(answer)


def anchors(chosen, flags, remaining, anchored):
    if not remaining:
        result = []
        for r, b in chosen:
            if anchored and r & C:
                if b & LOCAL:
                    return
                b |= LOCAL
            if r & (C | NINE):
                b |= O
            result.append((r, b))
        yield tuple(sorted(result)), 1
        return
    t, *left = remaining
    for j, (r, b) in enumerate(chosen):
        yield from anchors((*chosen[:j], (r | t, b), *chosen[j + 1 :]), flags, left, anchored)
    for b, m in flags.items():
        if m:
            rest = flags.copy()
            rest[b] -= 1
            for group, n in anchors((*chosen, (t, b)), rest, left, anchored):
                yield group, n * m


@cache
def tally(local, other, occupied, selected, flags, absent, anchored):
    totals = [0] * 4
    for chosen, weight in anchors(selected, dict(flags), absent, anchored):
        for i, n in enumerate(spectrum(local, other, occupied + anchored, chosen)):
            totals[i] += weight * n
    return tuple(totals)


@dataclass(frozen=True)
class Board:
    names: dict
    short: str
    long: str
    marks: dict

    @staticmethod
    def load(data, mode):
        _, x, y = next(variants(data / "raw"))
        layout = Layout("" if mode == "Y" else x, y, {"five": 5, "six": 6}.get(mode, 0))
        names = layout.bind(layout.short)
        for s in y:
            names.setdefault(s, s)
        marks = dict.fromkeys(names.values(), 0)
        for s in y[26:31]:
            marks[names[s]] |= C
        for s in y[:5] + y[14:]:
            marks[names[s]] |= O
        for s in set(layout.short) - set(y):
            marks[names[s]] |= C | NINE | O
        return Board(names, layout.short, y, marks)

    def pin(self, positions):
        result = {}
        for i, c in positions:
            s = self.names[self.long[i]]
            if result.setdefault(s, c) != c:
                return None
        local = [c for s, c in result.items() if s in self.short]
        if len(local) != len(set(local)):
            return None
        return result

    def counts(self, fixed):
        if fixed is None:
            return (0,) * 4
        focus = {self.names[s]: r for s, r in zip("C9O", roles, strict=True)}
        used = dict.fromkeys(ascii_uppercase, 0)
        chosen = Counter()
        absent = []
        occupied = 0
        local = []
        other = Counter()
        for s, m in self.marks.items():
            if s in focus:
                if s in fixed:
                    chosen[fixed[s]] |= focus[s]
                else:
                    absent.append(focus[s])
            elif s in fixed:
                used[fixed[s]] |= m
                if s in self.short:
                    if used[fixed[s]] & LOCAL:
                        return (0,) * 4
                    used[fixed[s]] |= LOCAL
                    occupied += 1
            elif s in self.short:
                local.append(m)
            else:
                other[m] += 1
        selected = tuple(sorted((r, used.pop(a)) for a, r in chosen.items()))
        flags = tuple(sorted(Counter(used.values()).items()))
        result = tally(
            tuple(sorted(local)),
            tuple(sorted(other.items())),
            occupied,
            selected,
            flags,
            tuple(sorted(absent)),
            self.names["C"] in self.short,
        )
        taken = len({v for s, v in fixed.items() if s in self.short})
        cost = len(self.short) - taken
        free = len(self.marks) - len(fixed) - cost
        if sum(result) != perm(26 - taken, cost) * 26**free:
            raise ArithmeticError("Lost completions")
        return result


def connected(data):
    boards = {mode: Board.load(data, mode) for mode in modes}
    for w, join in placed():
        pins = list(w.positions(join))
        for mode, board in boards.items():
            letters = board.pin(pins)
            if letters is None:
                continue
            yield mode, *w.fields(), join, *board.counts(letters)


def collect(data, out):
    out.mkdir(exist_ok=True, parents=True)
    baseline = ((mode, *Board.load(data, mode).counts({})) for mode in modes)
    write(out / "baseline.tsv", "mode zero one two three", baseline)
    write(
        out / "connected.tsv",
        "mode angle_start angle_kind angle distance_start distance_kind distance link zero one two three",
        connected(data),
    )
    distribution = Counter()
    for (name, _, shape, _, _), p in sequences(data):
        n = sum(not q.possible() for q in p.values())
        distribution[name, "all", n] += 1
        if shape:
            distribution[name, "match", n] += 1
    write(
        out / "controls.tsv", "source sample conflicts windows", ((*k, v) for k, v in sorted(distribution.items()))
    )


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path(sys.argv[2]))
