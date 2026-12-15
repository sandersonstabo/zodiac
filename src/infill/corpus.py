from dataclasses import dataclass
from pathlib import Path

import numpy as np


def letters(text):
    return bytes(c for c in text.upper() if 65 <= c <= 90)


EARLY = (
    "1969-07-31-letter-sf-examiner.txt",
    "1969-07-31-letter-vallejo-times-herald.txt",
    "1969-07-31-letter.txt",
    "1969-08-04-examiner.txt",
    "1969-10-13-examiner.txt",
    "1969-11-09-chronicle.txt",
    "1969-12-20-melvin.txt",
)


def early(path):
    for filename in EARLY:
        word = letters((path / filename).read_bytes())
        if not word:
            raise ValueError(f"Empty transcript {filename}")
        yield word


def brown(path, held):
    for i, row in enumerate((path / "cats.txt").read_bytes().splitlines(), 1):
        if (i % 5 == 0) != held:
            continue
        words = (path / row.split()[0].decode()).read_bytes().split()
        if not all(b"/" in word for word in words):
            raise ValueError("Expected tagged tokens")
        yield letters(b"".join(word.rsplit(b"/", 1)[0] for word in words))


def books(path, held):
    with path.open("rb") as stream:
        for i, line in enumerate(stream):
            if (i % 97 == 0) == held:
                yield line.rstrip(b"\n")


@dataclass(frozen=True)
class Windows:
    text: np.ndarray
    starts: np.ndarray
    counts: np.ndarray

    @staticmethod
    def of(documents):
        rows = [doc for doc in documents if len(doc) >= 32]
        if not rows:
            raise ValueError("No 32-letter windows available")
        text = np.frombuffer(b"".join(rows), np.uint8) - 65
        if text.max() > 25:
            raise ValueError("Expected uppercase letter documents")
        lengths = np.array(list(map(len, rows)), dtype=np.int64)
        return Windows(text, lengths.cumsum() - lengths, (lengths - 31).cumsum())

    def get(self, indices):
        documents = np.searchsorted(self.counts, indices, side="right")
        offsets = self.starts[documents] + indices - np.r_[0, self.counts][documents]
        return self.text[offsets[:, None] + np.arange(32)]

    def draw(self, count, rng):
        return self.get(rng.integers(0, self.counts[-1], count))


@dataclass(frozen=True)
class Training:
    books: Windows
    brown: Windows
    holdout: Windows

    @staticmethod
    def read(path: Path):
        return Training(
            Windows.of(books(path / "general.txt", False)),
            Windows.of(brown(path / "brown", False)),
            Windows.of(books(path / "general.txt", True)),
        )

    def draw(self, count, rng):
        n = count // 5
        return np.concatenate([self.books.draw(count - n, rng), self.brown.draw(n, rng)])


def conceal(rows, rng):
    batch = len(rows)
    x = np.arange(32)[None, :]
    short = rng.random((batch, 1)) < 0.20
    mode = rng.integers(0, 4, (batch, 1))
    visible = np.where(short, x < 13, True)
    probability = rng.uniform(0.025, 0.72, (batch, 1))
    random = rng.random(rows.shape) < probability
    runs = rng.integers(1, 7, (batch, 1))
    starts = rng.integers(0, np.where(short, 13, 32), (batch, 6))
    sizes = rng.integers(1, 7, (batch, 6))
    blocks = np.zeros_like(random)
    for i in range(6):
        a = starts[:, i : i + 1]
        blocks |= (i < runs) & (a <= x) & (x < a + sizes[:, i : i + 1])
    edges = np.sort(rng.integers(0, 20, (batch, 2)), axis=1)
    a, b = edges[:, :1], edges[:, 1:] + 7
    holes = ((x < a) | (x >= a + 7)) & ((x < b) | (x >= b + 6))
    masked = np.where(mode == 2, blocks, np.where((mode == 3) & ~short, holes & random, random))
    masked &= visible
    missing = np.flatnonzero(~masked.any(1))
    masked[missing, rng.integers(0, np.where(short[missing, 0], 13, 32))] = True
    inputs = np.where(visible, np.where(masked, 26, rows), 27)
    labels = np.where(masked, rows.astype(np.int64), -100)
    return inputs.astype(np.int64), labels
