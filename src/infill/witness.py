from dataclasses import dataclass

from .constraints import BORROW, LETTERS, merge, raw

SHORT = "ALFREDENEUMAN"


def stream(signs, text, label):
    return "".join(s for s, letter in zip(signs, text, strict=True) if letter == label)


def common_cycle(left, right):
    cycle = "".join(dict.fromkeys(right + left))
    return cycle if all(w in cycle * (len(w) + 1) for w in (left, right)) else None


def next_sign(signs, letter, text, sign):
    cycle = "".join(dict.fromkeys(stream(signs, text, letter)))
    return cycle[(cycle.index(sign) + 1) % len(cycle)]


@dataclass(frozen=True)
class Witness:
    short: str
    long: str
    text: str

    def check(self, case, original):
        if len(self.text) != 32 or set(self.text) - LETTERS or merge(self.text, case.visible) is None:
            return False
        if not all(self.text.startswith(token, at - 1)
                   for token, at in [("RADIANS", case.radians), ("INCHES", case.inches)]):
            return False
        signs = self.short + self.long
        if set(signs) - set(original) - {"!"}:
            return False
        if sum(a != b for a, b in zip(original, signs, strict=True)) != 4:
            return False
        key = {}
        for s, letter in zip(signs, SHORT + self.text, strict=True):
            if key.setdefault(s, letter) != letter:
                return False
        return all(common_cycle(stream(self.short, SHORT, c),
                                stream(self.long, self.text, c)) is not None for c in set(key.values()))

    def local(self):
        return "!" not in self.short


def construct(case, text):
    if len(text) != 32 or set(text) - LETTERS or merge(text, case.visible) is None:
        return None
    x = raw(13)
    y = case.signs
    a = next_sign(y, "A", text, "A")
    n = next_sign(y, "N", text, "M")
    spare = case.printed[case.inches + 3] if not case.borrow else "!"
    for c in sorted(BORROW, key=lambda q: (q not in text, q)):
        sign = y[text.index(c)] if c in text else spare
        u, v = (sign, "N") if c == "F" else ("N", sign)
        trial = Witness(f"AE{u}z0K0M0[{v}{a}{n}", y, text)
        if trial.check(case, x + case.printed):
            return trial
    return None
