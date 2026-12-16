import csv
from collections import Counter
from pathlib import Path
from unittest import TestCase


def edit(a, b):
    n, m = len(a), len(b)
    grid = [[n + m] * (m + 2) for _ in range(n + 2)]
    for j in range(m + 1):
        grid[1][j + 1] = j
    for i in range(n + 1):
        grid[i + 1][1] = i
    seen = {}
    for i, x in enumerate(a, 1):
        last = 0
        for j, y in enumerate(b, 1):
            s, t = seen.get(y, 0), last
            if x == y:
                last = j
            grid[i + 1][j + 1] = min(
                grid[i][j] + (x != y), grid[i][j + 1] + 1, grid[i + 1][j] + 1, grid[s][t] + (i - s) + (j - t) - 1
            )
        seen[x] = i
    return grid[n + 1][m + 1]


def check(literal, table):
    if len(literal) != len(table):
        return False
    key = dict(zip(table, literal, strict=True))
    return len(set(key.values())) == len(key) and "".join(key[s] for s in table) == literal


class Distances(TestCase):
    def test_actual_distances(self):
        data = Path("research/results/runs")
        pattern = "".join(Path("data/raw/z13.txt").read_text().split())
        counts = Counter()

        def record(r):
            return r["group"], len(r["observed"]), r["overlap"], r["profile"], r["edits"]

        def verify(r):
            self.assertTrue(check(r["reading"], pattern))
            self.assertEqual(edit(r["observed"], r["reading"]), int(r["edits"]))

        with (data / "intervals.tsv").open() as source:
            for row in csv.DictReader(source, delimiter="\t"):
                counts[record(row)] += 1
                verify(row)
        with (data / "repeats.tsv").open() as source:
            for row in csv.DictReader(source, delimiter="\t"):
                if not int(row["hits"]):
                    continue
                verify(row)
                if row["whole"] == "1":
                    continue
                special = row["group"] in {"z408", "z340", "earlier", "later"}
                known = row["profile"] in {"fixed", "free"}
                if row["profile"] == "forced" or (known and (special or row["edits"] == "0")):
                    self.assertEqual(counts.pop(record(row)), int(row["hits"]))
        self.assertEqual(counts, {})

    def test_edits_interacting_with_a_transposition(self):
        self.assertEqual(edit("ZY", "YXZ"), 2)
        self.assertEqual(edit("ABCD", "BDAC"), 3)
        self.assertEqual(edit("BROKEN", "BORKEN"), 1)
