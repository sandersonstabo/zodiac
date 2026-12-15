import argparse
import sys
from dataclasses import dataclass
from pathlib import Path

import numpy as np

from .constraints import BORROW, LETTERS, Row, placements
from .forecast import Network, Predictions
from .passages import fill_order, readable
from .witness import construct


def encode(text):
    return np.array([26 if c == "." else ord(c) - 65 for c in text])


@dataclass(frozen=True)
class Rules:
    masks: np.ndarray
    initial: int
    future: tuple[int, ...]
    borrow: bool

    @staticmethod
    def build(order, rows, borrow):
        if not rows:
            raise ValueError("Inconsistent key constraints")
        masks = np.zeros((len(order), 26), dtype=object)
        for index, row in enumerate(rows):
            for j, site in enumerate(order):
                for c in row.choices[site]:
                    masks[j, ord(c) - 65] |= 1 << index
        future = [0] * (len(order) + 1)
        for j in reversed(range(len(order))):
            future[j] = future[j + 1] | masks[j, 5] | masks[j, 12]
        return Rules(masks, (1 << len(rows)) - 1, tuple(future), borrow)

    def extend(self, depth, branches, pending):
        matched = branches[:, None] & self.masks[depth]
        if self.borrow:
            remaining = pending[:, None] & ~np.isin(np.arange(26), (5, 12))
            matched = np.where(remaining, matched & self.future[depth + 1], matched)
        else:
            remaining = np.zeros(matched.shape, dtype=bool)
        return matched, remaining


@dataclass(frozen=True)
class Ranked:
    words: np.ndarray
    scores: np.ndarray
    lost: float
    discarded: float
    states: int

    @property
    def kept(self):
        return np.exp(self.scores).sum()


def ranked(source, order, predict, rules, width):
    if width < 1 or sorted(order) != np.flatnonzero(source == 26).tolist():
        raise ValueError("Invalid width or schedule")
    words = source[None, :].copy()
    scores = np.zeros(1)
    branches = np.array([rules.initial], dtype=object)
    pending = np.array([rules.borrow])
    lost = 0.0
    discarded = -np.inf
    states = 0
    for depth, site in enumerate(order):
        states += len(words)
        probs = predict(words, np.full(len(words), site))
        if (probs.shape != (len(words), 26) or not np.all((probs > 0) & (probs <= 1))
                or not np.allclose(probs.sum(1), 1, rtol=1e-6)):
            raise ValueError("Invalid forecast")
        next_states, next_pending = rules.extend(depth, branches, pending)
        indices = np.flatnonzero(next_states)
        if not len(indices):
            raise ValueError("All remaining branches were impossible")
        log_p = (np.log(probs) + scores[:, None]).ravel()
        entries = indices[np.argsort(-log_p[indices], kind="stable")]
        if len(entries) > width:
            lost += np.exp(log_p[entries[width:]]).sum()
            discarded = max(discarded, log_p[entries[width]])
        best = entries[:width]
        branches = next_states.ravel()[best]
        pending = next_pending.ravel()[best]
        scores = log_p[best]
        words = words[best // 26]
        words[:, site] = best % 26
    if pending.any():
        raise ValueError("Unfulfilled sign inventory")
    return Ranked(words, scores, lost, discarded, states)


def variants(case, order):
    rows = list(case.rows())
    borrow = case.borrow and BORROW.isdisjoint(case.visible)
    yield "open", Rules.build(order, [Row((LETTERS,) * 32)], False)
    key = Rules.build(order, rows, False)
    yield "key", key
    yield "inventory", Rules(key.masks, key.initial, key.future, borrow)
    phrase = case.constrain("." * 5 + "YOUAND" + "." * 21)
    if phrase is not None:
        yield "youand", Rules.build(order, list(phrase.rows()), borrow)


def run(predictor, widths, keep):
    print("radians", "inches", "test", "model", "beam", "rank", "word", "log_score",
          "largest_pruned", "certified", "kept", "lost", "states", "short", "local", sep="\t")
    prefix = "infill" if predictor.network is not None else "counts"
    for case in placements():
        source = encode(case.visible)
        order = fill_order(source == 26)
        for kind, rules in variants(case, order):
            for adjust in ("general", "writer"):
                label = prefix if adjust == "general" else prefix + "_writer"

                def predict(rows, at):
                    return predictor.predict(rows, at, "target", adjust)

                for width in widths:
                    result = ranked(source, order, predict, rules, width)
                    for rank, (row, weight) in enumerate(zip(result.words, result.scores, strict=True), 1):
                        trial = construct(case, readable(row))
                        if kind != "open" and (not trial or kind != "key" and not trial.local()):
                            raise ValueError("Independent sign reconstruction rejected a candidate")
                        if rank <= keep:
                            print(case.radians, case.inches, kind, label, width, rank, readable(row),
                                  f"{weight:.12g}", f"{result.discarded:.12g}",
                                  int(weight > result.discarded), f"{result.kept:.12g}",
                                  f"{result.lost:.12g}", result.states, trial.short if trial else "-",
                                  int(trial is not None and trial.local()), sep="\t")
        sys.stdout.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--model", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--width", nargs="+", type=int, default=(32, 512))
    parser.add_argument("--keep", type=int, default=8)
    args = parser.parse_args()
    network = Network(args.model, args.threads) if args.model else None
    run(Predictions(args.folder, network), args.width, args.keep)
