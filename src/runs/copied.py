import sys
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from string import ascii_uppercase

from catalog import variants, write
from wheels import strict
from whole import problems, repeated, terms


@dataclass(frozen=True)
class Edit:
    action: str
    site: int
    signs: str

    def fill(self, glyph):
        return self.signs.replace("~", glyph)


def changes(signs):
    if "~" in signs:
        raise ValueError("Reserved glyph in input")
    yield Edit("same", 0, signs)
    for i in range(len(signs)):
        yield Edit("drop", i + 1, signs[:i] + signs[i + 1 :])
        yield Edit("replace", i + 1, signs[:i] + "~" + signs[i + 1 :])
        if i + 1 < len(signs) and signs[i] != signs[i + 1]:
            yield Edit("swap", i + 1, signs[:i] + signs[i + 1] + signs[i] + signs[i + 2 :])
    for i in range(len(signs) + 1):
        yield Edit("insert", i + 1, signs[:i] + "~" + signs[i:])


def letters(signs, text):
    table = {}
    for glyph, letter in zip(signs, text, strict=True):
        if table.setdefault(glyph, letter) != letter:
            return None
    return table


def conflicts(x, y, key):
    groups = defaultdict(str)
    for glyph, letter in key.items():
        groups[letter] += glyph
    return "".join(sorted(a for a, g in groups.items() if not strict(x, y, [g])))


def sources(x, y, phrases):
    if "~" in x:
        raise ValueError("Reserved glyph in input")
    bylength = defaultdict(list)
    for phrase in phrases:
        text = phrase.replace(" ", "")
        bylength[len(text)].append((text, phrase))
    for edit in changes(y):
        pairs = repeated(edit.signs)
        for text, phrase in bylength[len(edit.signs)]:
            if problems(text, pairs):
                continue
            for glyph in dict.fromkeys(y + x + "~" if "~" in edit.signs else "-"):
                z = edit.fill(glyph)
                if z == y and edit.action != "same":
                    continue
                key = letters(z, text)
                if key is None:
                    continue
                yield edit, glyph, z, phrase, key


def completions(x, z, key, alphabet=ascii_uppercase):
    private = [s for s in dict.fromkeys(x) if s not in key]
    for choices in product(alphabet, repeat=len(private)):
        full = key | dict(zip(private, choices, strict=True))
        if not conflicts(x, z, full):
            yield "".join(full[s] for s in x), full


def collect(data, out):
    _, x, y = next(variants(data / "raw"))
    rows = []
    pairs = []
    for edit, glyph, z, phrase, key in sources(x, y, terms()):
        bad = conflicts("", z, key)
        joint = conflicts(x, z, key)
        mask = "".join(key.get(c, "?") for c in x)
        row = (edit.action, edit.site, glyph, z, phrase.replace(" ", ""), phrase)
        rows.append((*row, bad or "-", joint or "-", mask))
        if joint:
            continue
        for text, full in completions(x, z, key):
            links = "".join(b for a, b in zip("N0K", "LPW", strict=True) if full[a] == full[b])
            pairs.append((*row, text, len(set(text)), links or "-"))
    out.mkdir(exist_ok=True, parents=True)
    titles = "action site glyph signs y phrase "
    write(out / "repairs.tsv", titles + "badY badJoint mask", rows)
    write(out / "pairs.tsv", titles + "x distinct links", pairs)


if __name__ == "__main__":
    collect(*map(Path, sys.argv[1:]))
