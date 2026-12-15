from argparse import ArgumentParser
from pathlib import Path

from src.infill.passages import readable, trials


def generate(directory):
    for group in trials(directory):
        for i, (observed, truth) in enumerate(zip(group.inputs, group.truth, strict=True)):
            print(group.source, i + 1, group.patterns[i] + 1, readable(observed), readable(truth), sep="\t")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    generate(parser.parse_args().directory)
