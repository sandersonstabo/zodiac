import csv
from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import groupby, product
from operator import itemgetter
from pathlib import Path
from string import ascii_uppercase

from .passages import candidates, messages


def corrections(path, originals):
    revised = defaultdict(dict)
    for line in path.read_text().splitlines():
        key, start, before, after = line.split()
        site = int(start)
        for source, target in zip(before, after, strict=True):
            if source == "-":
                continue
            if originals[key][site-1] != source:
                raise ValueError("Correction shifted from source")
            if target not in ("-", source):
                if site in revised[key]:
                    raise ValueError("Overlapping corrections")
                revised[key][site] = target
            site += 1
    return revised


def center(site, width, length):
    return max(1, min(site-(width-1)//2, length-width+1))


def rank(keys, target):
    return sum(weight >= keys[target] for weight in keys.values())


@dataclass(frozen=True)
class Revision:
    unchanged: int
    changed: int
    choices: dict

    def joint(self, width):
        return self.unchanged * (25 * width) + self.changed

    def best(self):
        return max(self.choices, key=self.choices.get)

    def probability(self, width):
        return Fraction(sum(self.choices.values()), self.joint(width))

    @staticmethod
    def read(row, letter):
        keep = int(row["unchanged"])
        changed = int(row["changed"])
        options = dict(zip(ascii_uppercase, map(int, row["choices"].split(",")), strict=True))
        if keep <= 0 or options.pop(letter) != 0 or min(options.values()) <= 0:
            raise ValueError("Invalid correction weights")
        return Revision(keep, changed, options)


def collect(stream, originals):
    names = itemgetter("source", "width", "start")
    used = set()
    for (key, width, start), block in groupby(csv.DictReader(stream, delimiter="\t"), names):
        width, start = int(width), int(start)
        if (key, width, start) in used:
            raise ValueError("Duplicate window")
        used.add((key, width, start))
        end = start + width
        values = {}
        for site, row in zip(range(start, end), block, strict=True):
            if int(row["site"]) != site:
                raise ValueError("Window is misaligned")
            values[site] = Revision.read(row, originals[key][site-1])
        joint = {(v.unchanged, v.changed) for v in values.values()}
        if len(joint) != 1 or sum(sum(v.choices.values()) for v in values.values()) != values[start].changed:
            raise ValueError("Mass mismatch")
        yield key, width, start, values
    expected = {(key, n, i+1) for key, text in originals.items()
                for n in ((13, 32) if len(text) > 32 else (len(text),)) for i in range(len(text)-n+1)}
    if expected != used:
        raise ValueError("Missing or extraneous passage")


def classify(key, width, start, block, labels):
    first = block[start]
    top = max(block, key=lambda i: block[i].choices[block[i].best()])
    target = block[top].best()
    weight = block[top].choices[target]
    ties = sum(x == weight for v in block.values() for x in v.choices.values())
    correct = int(ties == 1 and labels.get(top) == target) if labels else "-"
    return (key, width, start, top, target, ties, correct, int(weight > 25*width*first.unchanged),
            f"{weight/(25*width*first.unchanged):.12g}", f"{first.changed/first.joint(width):.12g}")


def location(key, original, width, observations, labels):
    if set(observations) != set(range(1, len(original)+1)):
        raise ValueError("Missing centered predictions")
    probs = {i: r.probability(width) for i, r in observations.items()}
    for site, row in sorted(observations.items()):
        target = labels.get(site)
        suggestion = row.best()
        before = 25*width*row.unchanged
        yield (key, width, site, original[site-1], target or "-", suggestion,
               rank(probs, site), rank(row.choices, target) if target else "-",
               rank(row.choices, suggestion), int(row.choices[suggestion] > before),
               f"{float(probs[site]):.12g}", f"{row.choices[suggestion]/before:.12g}")


def save(path, header, rows):
    with path.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(header.split())
        writer.writerows(rows)


def assess(directory, results, output):
    known = messages()
    targets = {**known, **dict(candidates(directory))}
    revised = corrections(Path("data/solutions/edits.tsv"), known)
    centers = defaultdict(dict)
    review = []
    with results.open() as stream:
        for key, width, start, block in collect(stream, targets):
            review.append(classify(key, width, start, block, revised.get(key, {})))
            if key in known:
                for site, row in block.items():
                    if start == center(site, width, len(known[key])):
                        centers[key, width][site] = row
    output.mkdir(parents=True, exist_ok=True)
    save(output / "windows.tsv", "source width start best letter ties listed favored odds changed", review)
    save(output / "sites.tsv",
         "source width site literal proposed best rank letter_rank ties favored posterior odds",
         (r for key, width in product(known, (13, 32))
          for r in location(key, known[key], width, centers[key, width], revised[key])))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    assess(args.directory, args.results, args.output)
