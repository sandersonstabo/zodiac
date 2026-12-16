import csv
import random
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from string import ascii_lowercase, ascii_uppercase

from catalog import write
from complete import draws


@dataclass(frozen=True)
class Source:
    code: str
    signs: str
    text: str
    key: dict
    edits: dict
    gaps: dict

    @staticmethod
    def load(data, code):
        signs = "".join((data / "raw" / f"{code}.txt").read_text().split())
        root = data / "solutions"
        if code == "z340":
            indices = [int(x) - 1 for x in (root / "z340-route.tsv").read_text().split()]
            if sorted(indices) != list(range(len(signs))):
                raise ValueError("Invalid reading order")
            signs = "".join(signs[j] for j in indices)
        elif code == "z408":
            signs = signs[:390]
        else:
            raise ValueError("Unrecognized cipher")
        with (root / f"{code}-key.tsv").open() as f:
            key = dict(csv.reader(f, delimiter="\t"))
        text = "".join(c for c in (root / f"{code}.txt").read_text() if c in ascii_uppercase)[: len(signs)]
        if text != "".join(key[c] for c in signs):
            raise ValueError("Key mismatch")
        edits = {}
        gaps = defaultdict(str)
        with (root / "edits.tsv").open() as f:
            for name, start, raw, correct in csv.reader(f, delimiter="\t"):
                if name != code:
                    continue
                pos = int(start) - 1
                for x, y in zip(raw, correct, strict=True):
                    if x == "-":
                        gaps[pos] += y
                        continue
                    if x != text[pos]:
                        raise ValueError("Correction mismatch")
                    if x != y:
                        edits[pos] = y.replace("-", "")
                    pos += 1
        return Source(code, signs, text, key, edits, dict(gaps))

    def pairs(self):
        candidates = []
        for j in range(len(self.signs) - 31):
            counts = Counter(self.signs[j : j + 32])
            if len(counts) == 29 and max(counts.values()) == 2:
                candidates.append((j, counts))
        for i in range(len(self.signs) - 12):
            if len(set(self.text[i : i + 13])) != 8:
                continue
            groups = defaultdict(set)
            for s in self.signs[i : i + 13]:
                groups[self.key[s]].add(s)
            a = set(self.signs[i : i + 13])
            for j, counts in candidates:
                if i < j + 32 and j < i + 13 or len(a & counts.keys()) != 5:
                    continue
                yield i, j, groups, counts

    def normalize(self, position, mask):
        out = ""
        for offset, c in enumerate(mask):
            site = position + offset
            if c.islower():
                out += c
                continue
            if c != self.text[site]:
                raise ValueError("Observed letters disagree")
            if offset and mask[offset - 1].isupper():
                out += self.gaps.get(site, "")
            out += self.edits.get(site, c)
        return out


def trial(src, i, j, groups, counts):
    rng = random.Random(1066904 + 10**6 * len(src.signs) + i * 1000 + j)
    linked, isolated = [], []
    for signs in groups.values():
        n = sum(counts[s] for s in signs)
        if len(signs) <= 2 and n <= 1:
            (linked if n else isolated).append(signs)
    if len(linked) < 2 or not isolated:
        return
    extra = [s for s, n in counts.items() if n == 1 and s not in src.signs[i : i + 13]]
    selected = rng.sample(linked, 2) + rng.sample(isolated, 1) + [{s} for s in rng.sample(extra, 3)]
    tokens = ascii_lowercase[:6]
    labels = {s: c for c, signs in zip(tokens, selected, strict=True) for s in signs}
    letters = {c: src.key[s] for s, c in labels.items()}
    demand = [len(a) for a in selected]
    x, y = src.signs[i : i + 13], src.signs[j : j + 32]
    fixed = {s: src.key[s] for s in set(x + y) - labels.keys()}
    stock = Counter(src.key.values()) - Counter(fixed.values())
    used = Counter(src.key[s] for s in labels)
    banned = {fixed[s] for s in x if s in fixed}
    hidden = [letters[t] for t in tokens[:3]]
    if not used <= stock or len(set(hidden) | banned) != 8:
        raise ValueError("Excludes true assignments")
    ways = draws(stock, banned, demand[:3], 3)

    def mask(s):
        return "".join(labels.get(c, src.key[c]) for c in s)

    a, b = mask(x), mask(y)
    restore = str.maketrans(letters)
    c = src.normalize(j, b)
    bad = sum(int(i + k in src.edits) for k, t in enumerate(a) if t.islower()) + sum(
        int(j + k in src.edits) for k, t in enumerate(b) if t.islower()
    )
    id_ = f"{src.code}-{i + 1}-{j + 1}"
    point = (id_, a, b, c, "".join(map(str, demand)), "".join(str(stock[t]) for t in ascii_uppercase), ways)
    truth = ("key-" + id_, a.translate(restore), b.translate(restore), c.translate(restore), "-", "0" * 26, 1)
    if truth[1] != src.text[i : i + 13] or truth[2] != src.text[j : j + 32]:
        raise ValueError("Hidden group mismatch")
    return point, truth, bad


def trials(data):
    for name in ("z408", "z340"):
        src = Source.load(data, name)
        for pair in src.pairs():
            case = trial(src, *pair)
            if case:
                yield case


def search(data, path):
    all_trials = list(trials(data))
    write(
        path / "controls.tsv",
        "id x y normalized costs stock count",
        (item for case in all_trials for item in case[:2]),
    )
    write(
        path / "masks.tsv",
        "id x y normalized costs stock count actual_x actual_y actual_normalized hidden_edits",
        ((*item, *truth[1:4], bad) for item, truth, bad in all_trials),
    )


if __name__ == "__main__":
    search(Path(sys.argv[1]), Path(sys.argv[2]))
