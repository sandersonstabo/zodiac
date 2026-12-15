import csv
from dataclasses import dataclass
from pathlib import Path

import numpy as np

from .context import solution
from .corpus import Windows, brown


def fill_order(mask):
    missing = set(np.flatnonzero(mask).tolist())
    result = []
    while missing:
        def rank(i):
            return tuple(
                sum(0 <= j < len(mask) and j not in missing for j in [i - d, i + d])
                for d in range(1, 5)
            ) + (-i,)
        selected = max(missing, key=rank)
        missing.remove(selected)
        result.append(selected)
    return result


def patterns(width):
    if width == 13:
        signs = "".join(Path("data/raw/z13.txt").read_text().split())
        return np.array([[signs.index(s) == i for i, s in enumerate(signs)]])
    if width != 32:
        raise ValueError("Expected 13 or 32 letters")
    with Path("research/results/misprint/forced.tsv").open() as stream:
        rows = csv.DictReader(stream, delimiter="\t")
        return np.array([[c == "." for c in row["plain"]] for row in rows])


def coded(word):
    encoded = np.frombuffer(word, np.uint8) - 65
    if np.any(encoded > 25):
        raise ValueError("Expected uppercase text")
    return encoded


def readable(row):
    return "".join(chr(int(c) + 65) if c < 26 else "." for c in row if c != 27)


@dataclass(frozen=True)
class Passages:
    source: str
    width: int
    truth: np.ndarray
    inputs: np.ndarray
    positions: np.ndarray
    patterns: np.ndarray
    lengths: np.ndarray

    @staticmethod
    def build(source, rows, masks):
        size, width = rows.shape
        if width > 32 or masks.shape[1] != width or not np.all(rows < 26):
            raise ValueError("Incompatible passages and masks")
        which = np.arange(size) % len(masks)
        padded = np.pad(rows.astype(np.int64), ((0, 0), (0, 32 - width)), constant_values=27)
        visible = padded.copy()
        visible[:, :width] = np.where(masks[which], 26, rows)
        orders = [fill_order(row) for row in masks]
        count = np.array(list(map(len, orders)))
        if count.min() < 1:
            raise ValueError("Expected masked positions")
        schedule = np.array([order + [-1] * (count.max() - len(order)) for order in orders])
        return Passages(source, width, padded, visible, schedule[which], which, count[which])

    def probes(self, mode):
        rows, steps = np.nonzero(self.positions >= 0)
        at = self.positions[rows, steps]
        if mode == "open":
            values = self.inputs[rows].copy()
        elif mode == "single":
            values = self.truth[rows].copy()
            values[np.arange(len(rows)), at] = 26
        elif mode == "restored":
            values = self.inputs[rows].copy()
            for index in range(self.positions.shape[1]):
                previous = np.flatnonzero(steps > index)
                p = self.positions[rows[previous], index]
                values[previous, p] = self.truth[rows[previous], p]
        else:
            raise ValueError("Unknown context mode")
        return rows, at, values, self.truth[rows, at]


def trials(directory):
    rng = np.random.default_rng(20261215)
    held = Windows.of(brown(directory / "brown", True))
    for width in (13, 32):
        masks = patterns(width)
        total = 0
        for code in ("z408", "z340"):
            data = coded(solution(code))
            rows = np.lib.stride_tricks.sliding_window_view(data, width)
            total += len(rows)
            yield Passages.build(code, rows, masks)
        yield Passages.build("brown", held.draw(total, rng)[:, :width], masks)
