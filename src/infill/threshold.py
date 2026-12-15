import argparse
import csv
from pathlib import Path

import numpy as np

from .blend import local_product, locals_for
from .context import neighborhood
from .forecast import Network, Predictions
from .frontier import Finalists
from .passages import readable, trials


def verify(inputs, order, network, local, path, limit, chunk=256):
    if sorted(order) != np.flatnonzero(inputs == 26).tolist() or chunk < 1 or not 0 < limit <= 1:
        raise ValueError("Invalid search conditions")
    current = inputs[None].copy()
    accumulated = np.ones((1, 2))
    excluded = 0
    examined = 0
    width = 1
    for site in order:
        next_text, next_mass = [], []
        examined += len(current)
        for start in range(0, len(current), chunk):
            words = current[start:start + chunk]
            at = np.full(len(words), site)
            left = network(words, at)
            right = local_product(local, neighborhood(words, at))
            pair = np.stack((left, right), axis=2)
            if not np.all((pair > 0) & (pair <= 1)):
                raise ValueError("Nonmonotone component")
            if not path:
                pair = pair.mean(axis=2, keepdims=True)
            mass = pair * accumulated[start:start + len(words), None, :]
            score = mass.mean(axis=2)
            below = score < limit
            if below.any():
                excluded = max(excluded, score[below].max())
            selected, letter = np.nonzero(~below)
            if len(selected):
                expanded = words[selected]
                expanded[:, site] = letter
                next_text.append(expanded)
                next_mass.append(mass[selected, letter])
        if not next_text:
            raise ArithmeticError("Candidate did not reach its lower bound")
        current = np.concatenate(next_text)
        accumulated = np.concatenate(next_mass)
        width = max(width, len(current))
    scores = np.log(accumulated.mean(axis=1))
    rank = np.argsort(-scores, kind="stable")
    return Finalists(current[rank], scores[rank], np.log(excluded) if excluded else -np.inf, examined, width)


def confirmations(inputs, source, predictor):
    with source.open() as stream:
        hits = [r for r in csv.DictReader(stream, delimiter="\t") if r["rank"] == "1"]
    print("source\twidth\tindex\tmodel\trank\tbest\tlog_best\tlog_candidate\tlargest_pruned\t"
          "states\tmax_frontier\tretained")
    for cases in trials(inputs):
        tables = dict(locals_for(predictor, cases.source))
        for row in hits:
            if row["source"] != cases.source or int(row["width"]) != cases.width:
                continue
            style, name = row["model"].split("_")
            index = int(row["index"]) - 1
            saved = float(row["log_score"])
            final = verify(cases.inputs[index], cases.positions[index, :cases.lengths[index]],
                           predictor.network.predict, tables[name], style == "path", np.exp(saved - 1e-4))
            found = np.flatnonzero((final.strings == cases.truth[index]).all(axis=1))
            if len(found) != 1 or abs(final.scores[found[0]] - saved) > 1e-4:
                raise ArithmeticError("Candidate differs on rescoring")
            score = final.scores[found[0]]
            rank = np.count_nonzero(final.scores >= score)
            print(cases.source, cases.width, index + 1, row["model"], rank, readable(final.strings[0]),
                  f"{final.scores[0]:.12g}", f"{score:.12g}", f"{final.discarded:.12g}", final.evaluated,
                  final.largest, len(final.scores), sep="\t", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    model = Network(args.folder / "general.pt", args.threads)
    confirmations(args.inputs, args.results, Predictions(args.folder, model))
