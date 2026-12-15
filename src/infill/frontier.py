import argparse
import csv
from dataclasses import dataclass
from pathlib import Path

import numpy as np

from .forecast import Network, Predictions
from .passages import readable, trials


@dataclass(frozen=True)
class Finalists:
    strings: np.ndarray
    scores: np.ndarray
    discarded: float
    evaluated: int
    largest: int


def verify(inputs, schedule, predict, threshold, chunk=512):
    if sorted(schedule) != np.flatnonzero(inputs == 26).tolist() or chunk <= 0:
        raise ValueError("Invalid fill schedule")
    words = inputs[None, :].copy()
    values = np.array([0.0])
    discarded = -np.inf
    evaluated = 0
    largest = 1
    for site in schedule:
        rows, weights = [], []
        evaluated += len(words)
        for start in range(0, len(words), chunk):
            states = words[start : start + chunk]
            forecast = predict(states, np.full(len(states), site))
            if not ((forecast > 0).all() and (forecast <= 1).all()):
                raise ValueError("Invalid future bound")
            likelihoods = np.log(forecast) + values[start : start + len(states), None]
            low = likelihoods < threshold
            if low.any():
                discarded = max(discarded, likelihoods[low].max())
            carry, letters = np.nonzero(~low)
            if carry.size:
                extended = states[carry]
                extended[:, site] = letters
                rows.append(extended)
                weights.append(likelihoods[carry, letters])
        if not rows:
            raise ValueError("No complete word reaches the proposed threshold")
        words = np.concatenate(rows)
        values = np.concatenate(weights)
        largest = max(largest, len(words))
    order = np.argsort(-values, kind="stable")
    return Finalists(words[order], values[order], discarded, evaluated, largest)


def confirmations(inputs, results, predictor):
    with results.open() as stream:
        target = [r for r in csv.DictReader(stream, delimiter="\t") if r["rank"] == "1"]
    print("source\twidth\tindex\tmodel\trank\tbest\tlog_best\tlog_candidate\t"
          "largest_pruned\tstates\tmax_frontier\tretained")
    for cases in trials(inputs):
        for record in target:
            if record["source"] != cases.source or int(record["width"]) != cases.width:
                continue
            i = int(record["index"]) - 1
            saved = float(record["log_score"])
            mode = record["model"].split("_")
            adjustment = mode[1] if len(mode) == 2 else "general"
            def predict(rows, at):
                return predictor.predict(rows, at, cases.source, adjustment)
            result = verify(cases.inputs[i], cases.positions[i, :cases.lengths[i]],
                            predict, saved - (1e-4 if predictor.network else 1e-8))
            found = np.flatnonzero((result.strings == cases.truth[i]).all(axis=1))
            if len(found) != 1 or abs(result.scores[found[0]] - saved) > (1e-4 if predictor.network else 1e-8):
                raise ValueError("Beam candidate differs after re-evaluation")
            rank = np.count_nonzero(result.scores >= result.scores[found[0]])
            print(cases.source, cases.width, i + 1, record["model"], rank, readable(result.strings[0]),
                  f"{result.scores[0]:.12g}", f"{result.scores[found[0]]:.12g}", f"{result.discarded:.12g}",
                  result.evaluated, result.largest, len(result.scores), sep="\t", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("--model", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    engine = Network(args.model, args.threads) if args.model else None
    confirmations(args.inputs, args.results, Predictions(args.folder, engine))
