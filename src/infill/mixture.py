import argparse
from dataclasses import dataclass
from pathlib import Path

import numpy as np

from .blend import locals_for
from .context import close_context, neighborhood
from .forecast import Network, Predictions
from .passages import readable, trials
from .search import Beam


@dataclass(frozen=True)
class Branches:
    beam: Beam
    neural: np.ndarray
    local: np.ndarray

    @staticmethod
    def initial(inputs):
        values = np.zeros((len(inputs), 1))
        beam = Beam(inputs[:, None, :], values, np.full(len(inputs), -np.inf))
        return Branches(beam, values, values)

    def update(self, net, other, site, limit, path):
        size, active, width = self.beam.strings.shape
        first = np.log(net.reshape(size, active, 26)) + self.neural[:, :, None]
        second = np.log(other.reshape(size, active, 26)) + self.local[:, :, None]
        if path:
            extended = np.logaddexp(first, second) - np.log(2)
        else:
            mean = (net + other).reshape(size, active, 26) / 2
            extended = self.beam.log_scores[:, :, None] + np.log(mean)
        scores = extended.reshape(size, -1)
        row = np.arange(size)[:, None]
        top = np.argsort(-scores, axis=1, kind="stable")
        pruned = self.beam.largest_pruned
        if top.shape[1] > limit:
            pruned = np.maximum(pruned, scores[row[:, 0], top[:, limit]])
        take = top[:, :limit]
        strings = self.beam.strings[row, take // 26]
        strings[row, np.arange(take.shape[1]), site[:, None]] = take % 26
        return Branches(Beam(strings, scores[row, take], pruned),
                        first.reshape(size, -1)[row, take], second.reshape(size, -1)[row, take])


def shared_predictions(rows, sites, predict):
    samples = np.column_stack((rows, sites)).astype(np.uint8)
    keys = samples.view(np.dtype((np.void, samples.shape[1]))).ravel()
    _, selected, inverse = np.unique(keys, return_index=True, return_inverse=True)
    dist = predict(rows[selected], sites[selected])
    if dist.shape != (len(selected), 26) or not (
        np.all((dist > 0) & (dist <= 1)) and np.allclose(dist.sum(1), 1, rtol=1e-7)
    ):
        raise ValueError("Invalid component probabilities")
    return dist, inverse.ravel(), selected


def compare(inputs, schedule, predict, alternatives, width):
    if width < 1 or len(inputs) != len(schedule) or not alternatives:
        raise ValueError("A positive beam and at least one model are required")
    if not np.all((inputs == 26).sum(axis=1) == schedule.shape[1]):
        raise ValueError("Wrong number of missing positions")
    states = {(label, path): Branches.initial(inputs) for label in alternatives for path in (False, True)}
    for column in schedule.T:
        if np.any(column < 0) or np.any(column >= inputs.shape[1]):
            raise ValueError("Invalid schedule position")
        active = next(iter(states.values())).neural.shape[1]
        rows = np.vstack([s.beam.strings.reshape(-1, inputs.shape[1]) for s in states.values()])
        sites = np.tile(np.repeat(column, active), len(states))
        if not np.all(rows[np.arange(len(rows)), sites] == 26):
            raise ValueError("Scheduled letter was already assigned")
        net, which, selected = shared_predictions(rows, sites, predict)
        context = neighborhood(rows[selected], sites[selected])
        split = dict(zip(states, which.reshape(len(states), -1), strict=True))
        for label, weights in alternatives.items():
            local = close_context(weights, context)
            if not np.all(local > 0):
                raise ValueError("Nonpositive local probability")
            for path in (False, True):
                pos = split[label, path]
                states[label, path] = states[label, path].update(net[pos], local[pos], column, width, path)
    return {("path_" if path else "step_") + name: state.beam for (name, path), state in states.items()}


def run(predictor, inputs, width, chunk):
    print("source\twidth\tindex\tpattern\tdepth\tmodel\tbeam\trank\twinner\tlog_score\t"
          "largest_pruned\tcertified\tmass\tcorrect")
    for cases in trials(inputs):
        options = dict(locals_for(predictor, cases.source))
        for depth in np.unique(cases.lengths):
            members = np.flatnonzero(cases.lengths == depth)
            for start in range(0, len(members), chunk):
                keep = members[start : start + chunk]
                results = compare(cases.inputs[keep], cases.positions[keep, :depth],
                                  predictor.network.predict, options, width)
                for label, beam in results.items():
                    ranks = beam.ranks(cases.truth[keep])
                    certified = beam.certified()
                    mass = np.exp(beam.log_scores).sum(axis=1)
                    for i, j in enumerate(keep):
                        winner = beam.strings[i, 0]
                        correct = ((winner == cases.truth[j]) & (cases.inputs[j] == 26)).sum()
                        print(cases.source, cases.width, j + 1, cases.patterns[j] + 1, depth,
                              label, width, ranks[i], readable(winner), f"{beam.log_scores[i, 0]:.12g}",
                              f"{beam.largest_pruned[i]:.12g}", int(certified[i]), f"{mass[i]:.12g}",
                              correct, sep="\t", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--width", type=int, default=32)
    parser.add_argument("--chunk", type=int, default=32)
    args = parser.parse_args()
    network = Network(args.folder / "general.pt", args.threads)
    run(Predictions(args.folder, network), args.inputs, args.width, args.chunk)
