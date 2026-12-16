from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

from src.fills.trials import phrases
from src.infill.context import solution


def samples(document, words, size, count):
    def priority(entry):
        return sha256(f"{document}/{size}/{entry[0]}".encode()).digest()

    options = sorted(phrases(words, size), key=priority)
    if not options:
        raise ValueError((document, size))
    return [options[i % len(options)][1] for i in range(count)]


def controls(directory):
    for name in ("z408", "z340"):
        raw = solution(name).decode()
        for i in range(len(raw)-31):
            text = raw[i:i+32]
            for r in range(15, 21):
                yield name, i+1, r, text[:8]+text[14:r-1]+text[r+6:]
    with (directory / "general-words.txt").open("rb") as source:
        for document, line in enumerate(source):
            if document % 97:
                continue
            words = line.split()
            prefix = samples(f"{document}/prefix", words, 8, 64)
            groups = {0: ['']*64}
            groups.update({n: samples(document, words, n, 64) for n in range(1, 12)})
            for r in range(15, 21):
                for i in range(64):
                    yield f"book{document}", i+1, r, prefix[i]+groups[r-15][i]+groups[26-r][i]


def main():
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    for trial in controls(args.directory):
        print(*trial, sep="\t")


if __name__ == '__main__':
    main()
