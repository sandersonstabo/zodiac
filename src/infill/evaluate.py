import argparse
from pathlib import Path

import numpy as np

from .forecast import Network, Predictions
from .passages import trials


def measure(answers, probabilities, row):
    if (probabilities <= 0).any() or not np.allclose(probabilities.sum(1), 1, rtol=1e-6):
        raise ValueError("Invalid predictive distribution")
    value = probabilities[np.arange(len(answers)), answers]
    rank = (probabilities >= value[:, None]).sum(1)
    losses = np.bincount(row, -np.log(value))
    exact = np.bincount(row, rank != 1) == 0
    return (len(rank), (rank == 1).sum(), (rank <= 5).sum(), f"{losses.sum():.10f}", len(losses), exact.sum())


def run(predictor, inputs):
    print("source\twidth\tmode\tmodel\tletters\ttop1\ttop5\tloss\twindows\tall_first")
    for cases in trials(inputs):
        for mode in ("open", "restored", "single"):
            rows, at, values, truth = cases.probes(mode)
            for name, dist in predictor.distributions(values, at, cases.source):
                print(cases.source, cases.width, mode, name, *measure(truth, dist, rows), sep="\t", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--model", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    engine = Network(args.model, args.threads) if args.model else None
    run(Predictions(args.folder, engine), args.inputs)
