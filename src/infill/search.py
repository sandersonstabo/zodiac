import argparse
import sys
from dataclasses import dataclass
from pathlib import Path

import numpy as np

from .forecast import Network, Predictions
from .passages import readable, trials


@dataclass(frozen=True)
class Beam:
    strings: np.ndarray
    log_scores: np.ndarray
    largest_pruned: np.ndarray

    def ranks(self, truth):
        hits = np.all(self.strings == truth[:, None, :], axis=2)
        return np.where(hits.any(1), hits.argmax(1) + 1, 0)

    def certified(self):
        return self.log_scores[:, 0] > self.largest_pruned


def search(inputs, order, predict, width):
    batch, length = inputs.shape
    if len(order) != batch or width < 1 or order.ndim != 2:
        raise ValueError("Expected a fixed mask depth and positive beam width")
    if not np.all((inputs == 26).sum(1) == order.shape[1]):
        raise ValueError("Incomplete fill schedule")
    strings = inputs[:, None, :].copy()
    scores = np.zeros((batch, 1))
    largest = np.full(batch, -np.inf)
    rows = np.arange(batch)[:, None]
    for column in order.T:
        if np.any(column < 0) or np.any(column >= length):
            raise ValueError("Outside mask")
        active = scores.shape[1]
        if not np.all(strings[rows, np.arange(active), column[:, None]] == 26):
            raise ValueError("Repeated or already visible position")
        distribution = predict(strings.reshape(-1, length), np.repeat(column, active))
        if distribution.shape != (batch * active, 26) or not (
            np.all(distribution > 0) and np.all(distribution <= 1)
            and np.allclose(distribution.sum(1), 1, rtol=1e-6)
        ):
            raise ValueError("Invalid step probabilities")
        next_scores = np.log(distribution.reshape(batch, active, 26)) + scores[:, :, None]
        next_scores = next_scores.reshape(batch, -1)
        ranks = np.argsort(-next_scores, axis=1, kind="stable")
        if ranks.shape[1] > width:
            rejected = next_scores[rows[:, 0], ranks[:, width]]
            largest = np.maximum(largest, rejected)
        best = ranks[:, :width]
        scores = next_scores[rows, best]
        strings = strings[rows, best // 26]
        strings[rows, np.arange(best.shape[1]), column[:, None]] = best % 26
    return Beam(strings, scores, largest)


def run(predictor, inputs, width, chunk, adjustments):
    print("source\twidth\tindex\tpattern\tdepth\tmodel\tbeam\trank\twinner\tlog_score\t"
          "largest_pruned\tcertified\tmass\tcorrect")
    name = "counts" if predictor.network is None else "infill"
    for cases in trials(inputs):
        for adjustment in adjustments:
            if adjustment == "peer" and cases.source == "brown":
                continue
            def predict(rows, at):
                return predictor.predict(rows, at, cases.source, adjustment)
            label = name if adjustment == "general" else name + "_" + adjustment
            for depth in np.unique(cases.lengths):
                members = np.flatnonzero(cases.lengths == depth)
                for start in range(0, len(members), chunk):
                    selected = members[start : start + chunk]
                    order = cases.positions[selected, :depth]
                    beam = search(cases.inputs[selected], order, predict, width)
                    ranks = beam.ranks(cases.truth[selected])
                    mass = np.exp(beam.log_scores).sum(axis=1)
                    certified = beam.certified()
                    for i, j in enumerate(selected):
                        winner = beam.strings[i, 0]
                        correct = ((winner == cases.truth[j]) & (cases.inputs[j] == 26)).sum()
                        print(cases.source, cases.width, j + 1, cases.patterns[j] + 1, depth,
                              label, width, ranks[i], readable(winner), f"{beam.log_scores[i, 0]:.12g}",
                              f"{beam.largest_pruned[i]:.12g}", int(certified[i]), f"{mass[i]:.12g}",
                              correct, sep="\t")
                sys.stdout.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--model", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--beam", type=int, default=32)
    parser.add_argument("--chunk", type=int, default=48)
    parser.add_argument("--adjustments", nargs="+", choices=("general", "writer", "peer"),
                        default=("general", "writer", "peer"))
    args = parser.parse_args()
    engine = Network(args.model, args.threads) if args.model else None
    run(Predictions(args.folder, engine), args.inputs, args.beam, args.chunk, args.adjustments)
