import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
from string import ascii_uppercase

from assignments import Layout
from catalog import variants, write
from complete import Frame, ordinary
from profiles import key_counts
from ranking import read

literal = ("OUTWERENEFTON", "OUTWERENESTON", "OVERUFUNUSEON", "OVERUGUNUSEON")
phrase = "ONEINCHANDARADIAN"
pairs = dict(zip("CLPW", "AN0K", strict=True))
subsets = tuple("".join(s) for n in range(5) for s in combinations(pairs, n))


def align(key):
    return "".join(c for c, d in pairs.items() if key[c] == key[d])


def complete_count(stock, first, second, left, right):
    n = stock[first]
    if n > left:
        return 0
    ways = comb(left, n)
    spaces = left + right - n
    if first != second:
        if stock[second] > spaces:
            return 0
        ways *= comb(spaces, stock[second])
        spaces -= stock[second]
    return ways * ordinary(tuple(sorted(n for c, n in stock.items() if n and c not in (first, second))), spaces)


@dataclass(frozen=True)
class Trial:
    signs: Layout
    profiles: tuple
    x: str

    @classmethod
    def load(cls, data, pad, x):
        _, short, long = next(variants(data / "raw"))
        sizes = tuple(
            key_counts(data / "solutions" / f"z{m}-key.tsv") | Counter(ascii_uppercase * pad) for m in (408, 340)
        )
        return cls(Layout(short, long, 0), sizes, x)

    def known(self):
        symbols = self.signs.x + self.signs.y[8:25]
        letters = self.x + phrase
        key = dict(zip(symbols, letters, strict=True))
        if "".join(map(key.get, symbols)) != letters or len(set(self.x)) != len(self.signs.short):
            raise ValueError("Inconsistent X or Y phrase")
        if set(self.signs.x + self.signs.y) - key.keys() != set("C9J|#kLPW") or key["O"] != "C":
            raise ValueError("Unrecognized remaining signs")
        return key

    @property
    def stock(self):
        a, b = self.profiles
        return a & b

    @property
    def closed(self):
        a, b = self.profiles
        return "".join(c for c in ascii_uppercase if a[c] and a[c] == b[c])

    def completions(self, wanted):
        key = self.known()
        key.update({s: key[pairs[s]] for s in wanted})
        locked = Counter(key.values())
        if locked - self.stock:
            return 0
        left = self.stock - locked
        out = 0
        private = {key[c] for c in "N0K"}
        for a, b in product(key.get("C", self.closed), self.closed):
            if a not in self.closed or a in private or b in private:
                continue
            cost = Counter(b if "C" in key else a + b)
            if cost - left:
                continue
            out += complete_count(left - cost, a, b, 4, 3 - len(set(wanted) - {"C"}))
        return out

    def witness(self, prefix, suffix):
        text = self.x + prefix + phrase + suffix
        signs = self.signs.x + self.signs.y
        key = dict(zip(signs, text, strict=True))
        if "".join(map(key.get, signs)) != text or not self.signs.verify(key, *self.profiles):
            return None
        return align(key)


def lexicon(words):
    @cache
    def coverings(pattern):
        if not pattern:
            return ((),)
        result = []
        for word in words:
            if len(word) <= len(pattern) and all(a in allowed for a, allowed in zip(word, pattern)):
                result.extend((word, *rest) for rest in coverings(pattern[len(word) :]))
        return tuple(result)

    return coverings


def edits(cover, pattern):
    for i, options in enumerate(pattern):
        before, after = pattern[:i], pattern[i + 1 :]
        for words in cover(before + after):
            clean = "".join(words)
            for c in options:
                yield clean[:i] + c + clean[i:], words
        for words in cover(before + (ascii_uppercase,) + after):
            clean = "".join(words)
            for c in options:
                if c != clean[i]:
                    yield clean[:i] + c + clean[i + 1 :], words
        if after:
            for words in cover(before + (after[0], options) + after[1:]):
                clean = "".join(words)
                if clean[i] != clean[i + 1]:
                    yield clean[:i] + clean[i + 1] + clean[i] + clean[i + 2 :], words
    for i in range(len(pattern) + 1):
        for words in cover(pattern[:i] + (ascii_uppercase,) + pattern[i:]):
            clean = "".join(words)
            yield clean[:i] + clean[i + 1 :], words


def patterns(trial):
    x = trial.x
    closed = trial.closed
    available = "".join(sorted((trial.stock - Counter(trial.known().values())).keys()))
    left = (closed, closed, available, available, available, "C", available, x[9])
    right = (closed, x[1], available, x[3], available, available, closed)
    return left, right


def readings(cover, trial):
    left, right = patterns(trial)
    possible = defaultdict(set)
    stock = trial.stock
    for exact_left in (True, False):
        fixed = left if exact_left else right
        for words in cover(fixed):
            text = "".join(words)
            if exact_left:
                if (text + phrase).count(text[0]) != stock[text[0]]:
                    continue
                mask = (text[0],) + right[1:-1] + (text[1],)
            else:
                mask = (text[0], text[-1]) + left[2:]
            for test in cover(mask):
                side = "".join(test)
                prefix, suffix = (text, side) if exact_left else (side, text)
                if trial.witness(prefix, suffix) is not None:
                    raise ArithmeticError("Exact pairing contradicts the exclusion")
            for raw, clean in edits(cover, mask):
                start, end, prefix, suffix = (words, clean, text, raw) if exact_left else (clean, words, raw, text)
                if (prefix + phrase).count(prefix[0]) != stock[prefix[0]]:
                    continue
                links = trial.witness(prefix, suffix)
                if links is not None:
                    possible[prefix + phrase + suffix].add(
                        (links, int(exact_left), " ".join(start), " ".join(end))
                    )
    return possible


def run(data, out):
    cover = lexicon((data / "vocabulary" / "early.txt").read_text().split())
    previous = Counter()
    for row in read(out / "outside.tsv"):
        if row["lexicon"] == "early" and row["restricted"] == "0" and int(row["left"]) + int(row["right"]) <= 1:
            previous[row["x"], int(row["pad"]), int(row["width"])] += int(row["count"])
    totals = []
    passages = []
    for pad, x in product(range(2), literal):
        trial = Trial.load(data, pad, x)
        matches = readings(cover, trial)
        for y, group in sorted(matches.items()):
            if len({(links, side) for links, side, _, _ in group}) != 1:
                raise ArithmeticError("Reading belongs to multiple groups")
            for links, side, start, end in sorted(group):
                passages.append((pad, x, y, links or "-", "end" if side else "start", start, end))
        for wanted in subsets:
            expected = trial.completions(wanted)
            counts = [0, 0]
            splits = 0
            for group in matches.values():
                links, side, _, _ = next(iter(group))
                if set(wanted) <= set(links):
                    counts[side] += 1
                    splits += len(group)
            if sum(counts) > expected:
                raise ArithmeticError("Word matches exceed the number of extensions")
            if wanted in {"CLP", "CLPW"}:
                width = len(wanted) + 2
                if sum(counts) != previous[x, pad, width]:
                    raise ArithmeticError("The direct word count differs")
                if x in literal[:2]:
                    frame = Frame.load(data, pad, width)
                    locked = {frame.names[c]: v for c, v in trial.known().items()}
                    if frame.summary(locked)[0] != expected:
                        raise ArithmeticError("The prior counting formula gives a different result")
            totals.append((pad, x, wanted or "-", expected, *counts, splits))
    write(out / "links.tsv", "pad x required extensions edited_start edited_end splits", totals)
    write(out / "outer-readings.tsv", "pad x y present edited start end", passages)


if __name__ == "__main__":
    run(*map(Path, sys.argv[1:]))
