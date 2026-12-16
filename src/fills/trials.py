from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

from src.infill.context import solution
from src.spacing.vocabulary import EARLY, tokens


def phrases(words, width=13):
    end = 0
    letters = 0
    for start, word in enumerate(words):
        while end < len(words) and letters < width:
            letters += len(words[end])
            end += 1
        if letters == width:
            yield start + 1, b"".join(words[start:end]).decode()
        letters -= len(word)


def sample(document, words, limit=256):
    def order(entry):
        return sha256(f"{document}/{entry[0]}".encode()).digest()

    return sorted(phrases(words), key=order)[:limit]


def controls(directory):
    for source in ("z408", "z340"):
        raw = solution(source).decode()
        for start in range(len(raw) - 12):
            yield source, start + 1, raw[start:start + 13]
    with (directory / "general-words.txt").open("rb") as stream:
        for index, row in enumerate(stream):
            if index % 97 == 0:
                for offset, text in sample(index, row.split()):
                    yield f"book{index}", offset, text
    yield "z13", 1, "AAMNOTONOAMAN"


def build(directory, dest):
    dest.mkdir(parents=True, exist_ok=True)
    writer = [w for name in EARLY for w in tokens(directory / "letters" / name, False)]
    (dest / "writer.txt").write_bytes(b"\n".join(writer) + b"\n")
    with (dest / "samples.tsv").open("w") as stream:
        for trial in controls(directory):
            print(*trial, sep="\t", file=stream)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    build(args.inputs, args.dest)
