from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from src.infill.corpus import EARLY, brown, early, letters


def tokens(path, tagged):
    for field in path.read_bytes().split():
        if tagged:
            field, separator, _ = field.rpartition(b"/")
            if not separator:
                raise ValueError("Missing tag")
        value = letters(field)
        if value:
            yield value


def tables(directory):
    corpus = directory / "brown"
    books = [(corpus / line.split()[0].decode(), True)
             for i, line in enumerate((corpus / "cats.txt").read_bytes().splitlines(), 1) if i % 5]
    writer = [(directory / "letters" / name, False) for name in EARLY]
    for paths, texts in ((books, brown(corpus, False)), (writer, early(directory / "letters"))):
        counts = Counter()
        for (path, tagged), text in zip(paths, texts, strict=True):
            terms = list(tokens(path, tagged))
            if b"".join(terms) != text:
                raise ValueError("Tokens changed the original letters")
            counts.update(terms)
        yield counts


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    options = parser.parse_args()
    general, author = tables(options.directory)
    for word in sorted(general.keys() | author.keys()):
        print(word.decode(), general[word], author[word], sep="\t")
