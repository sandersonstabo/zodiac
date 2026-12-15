import argparse
import hashlib
from pathlib import Path

import numpy as np

from ..infill.context import combined, normalized, table


def envelope(costs):
    if not costs.ndim or any(dimension != 26 for dimension in costs.shape):
        raise ValueError("Expected an alphabet on each axis")
    result = np.full((27,) * costs.ndim, np.iinfo(np.uint32).max, dtype=np.uint32)
    result[(slice(0, 26),) * costs.ndim] = costs
    for axis in range(costs.ndim):
        view = np.moveaxis(result, axis, 0)
        view[26] = view[:26].min(axis=0)
    return result


def encode(probabilities):
    if np.any(probabilities <= 0) or not np.isfinite(probabilities).all():
        raise ValueError("Every letter must have positive finite probability")
    weights = np.rint(-4096 * np.log(normalized(probabilities.astype(np.float64))))
    if weights.max() > 1000000:
        raise ValueError("Loss outside supported range")
    return weights.astype(np.uint32)


def save(path, probabilities):
    digest = hashlib.sha256()
    offset = 0
    with path.open("wb") as stream:
        for depth in range(1, 6):
            size = 26 ** (depth - 1)
            costs = encode(probabilities[offset:offset+size]).reshape((26,) * depth)
            matrix = envelope(costs)
            digest.update(matrix)
            matrix.tofile(stream)
            offset += size
    if offset != len(probabilities):
        raise ValueError("Expected all contexts through four prefix characters")
    print(path.name, digest.hexdigest(), sep="\t")


def generate(inputs, output):
    general = combined(inputs)
    author = .75 * general + .25 * table(inputs, "author")
    save(output / "general.loss", general)
    save(output / "author.loss", author)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.inputs, args.output)
