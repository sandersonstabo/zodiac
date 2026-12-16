import sys
from itertools import pairwise
from pathlib import Path

from catalog import write
from holes import Source

from spacing import breaks
from src.infill.corpus import EARLY, brown, early
from src.spacing.vocabulary import tokens


def solved(data):
    for code in ("z408", "z340"):
        src = Source.load(data, code)
        cuts = sorted(breaks(data, code))
        yield code, code, " ".join(src.text[a:b] for a, b in pairwise(cuts))


def controls(data):
    for code in ("z408", "z340"):
        src = Source.load(data, code)
        cuts = breaks(data, code)
        for i in range(len(src.text) - 12):
            changed = any(i <= j < i + 13 for j in src.edits) or any(i < j < i + 13 for j in src.gaps)
            yield code, i + 1, int(i in cuts and i + 13 in cuts), int(changed), src.text[i : i + 13]


def documents(inputs):
    root = inputs / "brown"
    samples = [
        line.split()[0].decode()
        for i, line in enumerate((root / "cats.txt").read_bytes().splitlines(), 1)
        if i % 5
    ]
    for sub, names, texts in [
        ("brown", samples, brown(root, False)),
        ("letters", EARLY, early(inputs / "letters")),
    ]:
        for name, content in zip(names, texts, strict=True):
            terms = list(tokens(inputs / sub / name, sub == "brown"))
            if b"".join(terms) != content:
                raise ValueError("Word boundaries disagree with source text")
            yield sub, name, b" ".join(terms).decode()


def prepare(data, inputs, out):
    out.mkdir(parents=True, exist_ok=True)
    texts = list(documents(inputs))
    words = {w for group, _, s in texts if group == "letters" for w in s.split() if len(w) > 1 or w in ("A", "I")}
    archive = out / "early.txt"
    archive.write_text("".join(w + "\n" for w in sorted(words)))
    reference = data / "vocabulary" / "early.txt"
    if reference.exists() and archive.read_bytes() != reference.read_bytes():
        raise ValueError("Vocabulary differs from the proof input")
    write(out / "documents.tsv", "group document words", (*solved(data), *texts))
    write(out / "controls.tsv", "group position whole changed x", controls(data))


if __name__ == "__main__":
    prepare(*map(Path, sys.argv[1:]))
