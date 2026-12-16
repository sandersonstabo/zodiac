from argparse import ArgumentParser
from pathlib import Path

from src.spacing.vocabulary import EARLY, tokens


def framed(words):
    edges = {0: 0}
    offset = 0
    for i, word in enumerate(words, 1):
        offset += len(word)
        edges[offset] = i
    for pos, start in edges.items():
        if pos + 3 not in edges or pos + 13 not in edges:
            continue
        if edges.get(pos + 6) != edges[pos + 3] + 1 or edges.get(pos + 10) != edges[pos + 13] - 1:
            continue
        cue = words[start - 1] if start else b"-"
        yield start + 1, cue.decode(), b"".join(words[start:edges[pos + 13]]).decode()


def prepare(directory, dest):
    dest.mkdir(parents=True, exist_ok=True)
    with (dest / "sources.txt").open("wb") as writer:
        for name in EARLY:
            writer.write(b" ".join(tokens(directory / "letters" / name, False)) + b"\n")
    with (dest / "frames.tsv").open("w") as out, (directory / "general-words.txt").open("rb") as stream:
        for index, row in enumerate(stream):
            if index % 97 == 0:
                for trial in framed(row.split()):
                    print(index, *trial, sep="\t", file=out)
        print("z13", 1, "IS", "AAMNOTONOAMAN", sep="\t", file=out)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    prepare(args.inputs, args.dest)
