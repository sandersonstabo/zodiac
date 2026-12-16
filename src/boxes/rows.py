from src.infill.constraints import BORROW, LETTERS, Row, placements


def split(row, required):
    if not required:
        yield row
        return
    prefix = []
    for i, options in enumerate(row.choices):
        has = options & BORROW
        if has:
            yield Row((*prefix, has, *row.choices[i+1:]))
        rest = options - BORROW
        if not rest:
            return
        prefix.append(rest)


def integer(letters):
    return sum(1 << (ord(c)-65) for c in letters)


def observed(case):
    return Row(tuple(LETTERS if c == "." else frozenset(c) for c in case.visible))


def stock(rows, required):
    return [part for row in rows for part in split(row, required)]


def boxes(case):
    yield "open", [observed(case)]
    rows = list(case.rows())
    yield "key", rows
    yield "inventory", stock(rows, case.borrow)
    supplied = case.constrain("." * 5 + "YOUAND" + "." * 21)
    if supplied is not None:
        yield "supplied", [observed(supplied)]
        yield "youand", stock(supplied.rows(), case.borrow)


def encode():
    for case in placements():
        for name, rows in boxes(case):
            if not rows:
                raise ValueError("Missing legal rows")
            for row in rows:
                if len(row.choices) != 32 or not all(row.choices):
                    raise ValueError("Invalid row")
                print(case.radians, case.inches, name, *map(integer, row.choices), sep="\t")


if __name__ == "__main__":
    encode()
