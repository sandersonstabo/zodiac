import argparse
import os
from pathlib import Path
import subprocess

import numpy as np

from .corpus import books, brown, letters


def accumulate(program, documents, output):
    pending = output.with_suffix(".partial")
    with pending.open("wb") as target:
        with subprocess.Popen([program], stdin=subprocess.PIPE, stdout=target) as child:
            for text in documents:
                child.stdin.write(text)
                child.stdin.write(b"\n")
            child.stdin.close()
            status = child.wait()
    if status or pending.stat().st_size != 475255 * 26 * 4:
        raise ValueError(f"Count generation failed with status {status}")
    os.replace(pending, output)


def solution(source):
    path = Path("data/solutions") / f"{source}.txt"
    word = letters(path.read_bytes())
    if source not in ("z340", "z408") or len(word) != int(source[1:]):
        raise ValueError(f"Unexpected length for {source}")
    return word[:390]


def prepare(program, inputs, output):
    accumulate(program, books(inputs / "general.txt", False), output / "books.freq")
    accumulate(program, brown(inputs / "brown", False), output / "brown.freq")
    writer = (letters(f.read_bytes()) for f in sorted((inputs / "letters").glob("1969-*.txt")))
    accumulate(program, writer, output / "author.freq")
    for name in ("z408", "z340"):
        accumulate(program, [solution(name)], output / f"{name}.freq")


def smoothed(counts):
    probabilities = np.empty(counts.shape, np.float32)
    probabilities[0] = (counts[0] + 0.5) / (counts[0].sum() + 13.0)
    first = 1
    span = 1
    for _ in range(4):
        prior = probabilities[first - span : first]
        end = first + 26 * span
        updates = counts[first:end].reshape(26, span, 26)
        scale = updates.sum(axis=-1, keepdims=True, dtype=np.float32) + 8
        probabilities[first:end] = ((updates + 8 * prior) / scale).reshape(-1, 26)
        first = end
        span *= 26
    return probabilities


def table(directory, name):
    raw = np.memmap(directory / f"{name}.freq", mode="r", dtype=np.uint32)
    return smoothed(raw.reshape(-1, 26))


def combined(directory):
    general = table(directory, "books")
    general *= 0.8
    general += 0.2 * table(directory, "brown")
    return general


def normalized(values):
    return values / values.sum(-1, keepdims=True)


def proportional(logits):
    return normalized(np.exp(logits - logits.max(-1, keepdims=True)))


def neighborhood(inputs, positions):
    if inputs.ndim != 2 or len(inputs) != len(positions):
        raise ValueError("Expected one position per row")
    if np.any(positions < 0) or np.any(positions >= inputs.shape[1]):
        raise ValueError("Position outside the sequence")
    padded = np.pad(inputs, ((0, 0), (4, 4)), constant_values=27)
    return padded[np.arange(len(inputs))[:, None], positions[:, None] + np.arange(9)]


def close_context(weights, local):
    context = np.zeros((len(local), 1), dtype=np.int32)
    for prior in local[:, :4].T:
        a = prior.astype(np.int32)[:, None]
        context = np.where(a < 26, context * 26 + a + 1, 0)
    result = weights[context[:, 0]].astype(np.float64)
    last = np.arange(26, dtype=np.int32)
    subsequent = np.ones((len(local), 1), dtype=bool)
    for actual in local[:, 5:].T:
        value = actual[:, None]
        subsequent &= value < 26
        context = advance(context, last)
        result *= np.where(subsequent, weights[context, np.minimum(value, 25)], 1.0)
        last = np.minimum(value, 25)
    return normalized(result)


def advance(context, letter):
    reduced = np.where(context >= 18279, (context - 18279) % 17576 + 703, context)
    return reduced * 26 + 1 + letter


def conditional(weights, inputs, positions):
    return close_context(weights, neighborhood(inputs, positions))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("program", type=Path)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    prepare(args.program, args.inputs, args.output)
