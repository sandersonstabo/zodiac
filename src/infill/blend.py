import argparse
import csv
from pathlib import Path

import numpy as np

from .context import close_context, neighborhood, normalized
from .evaluate import measure
from .forecast import Network, Predictions
from .passages import trials


def local_product(weights, nearby):
    if not np.all(nearby[:, 4] == 26):
        raise ValueError("Targets must be hidden")
    words = np.repeat(nearby.astype(np.int64)[:, None, :], 26, axis=1)
    words[:, :, 4] = np.arange(26)
    score = np.ones(words.shape[:2])
    for i in range(4, 9):
        active = np.all(words[:, 0, 4:i + 1] < 26, axis=1)
        if not active.any():
            break
        index = np.zeros((active.sum(), 26), dtype=np.int64)
        chosen = words[active]
        contiguous = np.ones(index.shape, dtype=bool)
        for distance in range(1, 5):
            c = chosen[:, :, i - distance]
            contiguous &= c < 26
            index += contiguous * (c + 1) * 26 ** (distance - 1)
        score[active] *= weights[index, chosen[:, :, i]]
    return normalized(score)


def path_average(network, local, truth, rows):
    if not len(rows) or rows[0] != 0 or np.any((np.diff(rows) < 0) | (np.diff(rows) > 1)):
        raise ValueError("Consecutive groups required")
    sites = (np.arange(len(truth)), truth)
    starts = np.r_[0, np.flatnonzero(np.diff(rows)) + 1]
    half = np.log(2)
    logs = np.column_stack((np.log(network[sites]), np.log(local[sites])))
    cumulative = np.vstack((np.zeros(2), np.cumsum(logs, axis=0)))
    before = cumulative[:-1] - cumulative[starts[rows]]
    alpha = np.exp(before[:, 0] - np.logaddexp(before[:, 0], before[:, 1]))
    mixture = alpha[:, None] * network + (1 - alpha[:, None]) * local
    original = np.add.reduceat(logs, starts, axis=0)
    expected = np.logaddexp(original[:, 0], original[:, 1]) - half
    actual = np.add.reduceat(np.log(mixture[sites]), starts)
    if not np.allclose(actual, expected, atol=1e-8, rtol=0):
        raise ArithmeticError("Inconsistent mixture probabilities")
    return mixture


def locals_for(predictor, source):
    yield "general", predictor.general
    yield "writer", predictor.writer
    other = predictor.peer(source)
    if other is not None:
        yield "peer", other


def changes(neural, base, local, updated, truth):
    origin = neural.argmax(axis=1)
    final = updated.argmax(axis=1)
    chosen = (np.arange(len(truth)), final)
    gains = (origin != truth) & (final == truth)
    losses = (origin == truth) & (final != truth)
    small = local[chosen] < .01
    boost = local[chosen] / base[chosen] > 100
    return tuple(condition.sum() for condition in (
        gains, losses, losses & small, losses & boost, losses & small & boost,
    ))


def previous(directory):
    result = {}
    for prefix in ("counts", "infill"):
        with (directory / f"{prefix}.tsv").open() as stream:
            for r in csv.DictReader(stream, delimiter="\t"):
                key = r["source"], int(r["width"]), r["mode"], r["model"]
                result[key] = tuple(float(r[field]) for field in
                                    ("letters", "top1", "top5", "loss", "windows", "all_first"))
    return result


def evaluate(predictor, inputs, earlier):
    print("source\twidth\tmode\tmodel\tletters\ttop1\ttop5\tloss\twindows\tall_first\t"
          "gained\tlost\tunder_one\tabove_hundred\tboth")
    for cases in trials(inputs):
        for mode in ("open", "restored", "single"):
            rows, sites, values, truth = cases.probes(mode)
            label = cases.source, cases.width, mode
            local = neighborhood(values, sites)
            net = predictor.network.predict(values, sites)
            base = close_context(predictor.general, local)

            def emit(name, probability, differences=None):
                record = measure(truth, probability, rows)
                key = (*label, name)
                if key in earlier:
                    if not np.allclose(np.array(record, float), earlier[key], rtol=0, atol=1e-6):
                        raise ArithmeticError(f"Previous totals changed for {key}")
                print(*key, *record, *(differences or ["-"] * 5), sep="\t", flush=True)

            emit("infill", net)
            for suffix, weights in locals_for(predictor, cases.source):
                alternative = close_context(weights, local)
                independent = local_product(weights, local)
                if not np.allclose(alternative, independent, rtol=1e-12, atol=0):
                    raise ArithmeticError("Transition product disagrees with local model")
                emit("counts" + ("" if suffix == "general" else "_" + suffix), alternative)
                if suffix != "general":
                    ratio = normalized(net * independent / base)
                    emit("infill_" + suffix, ratio, changes(net, base, alternative, ratio, truth))
                emit("step_" + suffix, (alternative + net) / 2)
                if mode == "restored":
                    emit("path_" + suffix, path_average(net, alternative, truth, rows))


def options():
    parser = argparse.ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    return parser.parse_args()


if __name__ == "__main__":
    args = options()
    model = Network(args.folder / "general.pt", args.threads)
    evaluate(Predictions(args.folder, model), args.inputs, previous(args.folder))
