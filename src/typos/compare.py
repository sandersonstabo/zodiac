from argparse import ArgumentParser
from collections import Counter
from csv import DictReader, reader, writer
from functools import cache
from itertools import permutations
from pathlib import Path
from string import ascii_uppercase


def load(path):
    with path.open() as f:
        return list(DictReader(f, delimiter="\t"))


def proposed(data):
    changes = Counter()
    with (data / 'solutions/edits.tsv').open() as f:
        for name, start, raw, clean in reader(f, delimiter="\t"):
            solved = ''.join(c for c in (data / f'solutions/{name}.txt').read_text() if c in ascii_uppercase)
            if not solved.startswith(raw.replace('-', ''), int(start) - 1):
                raise ValueError((name, start, raw))
            changes.update((a, b) for a, b in zip(clean, raw, strict=True) if a != b)
    return changes


def difference(base, text):
    if base == text:
        return 'exact', '', '', ()
    if len(text) > len(base):
        found = [i for i in range(len(text)) if text[:i]+text[i+1:] == base]
        return 'insert', '-', text[found[0]], found
    if len(text) < len(base):
        found = [i for i in range(len(base)) if base[:i]+base[i+1:] == text]
        return 'delete', base[found[0]], '-', found
    changed = [i for i, (x, y) in enumerate(zip(base, text)) if x != y]
    if len(changed) == 1:
        i, = changed
        return 'substitute', base[i], text[i], (i,)
    a, b = changed
    if b != a+1 or base[a:b+1] != text[a:b+1][::-1]:
        raise ValueError((base, text))
    return 'swap', base[a:b+1], text[a:b+1], (a,)


def area(op, indices, n):
    if op == 'swap' and n-1 in indices:
        return 'cross'
    left = min(indices) < n or (op == 'insert' and n in indices)
    right = max(indices) >= n
    if left and right:
        return 'either'
    return 'number' if left else 'unit'


@cache
def fee(segments):
    signs = set(''.join(segments))
    size = len(signs)
    if size < 2 or size == sum(map(len, segments)):
        return 0
    first, *rest = sorted(signs)
    edges = [(x, y) for part in segments for x, y in zip(part, part[1:])]
    low = 6
    for order in permutations(rest):
        indices = {c: i for i, c in enumerate((first,) + order)}
        low = min(low, sum((indices[y]-indices[x]-1) % size for x, y in edges))
        if low == 0:
            return 0
    return low


def inspect(row, x, y):
    key = {}
    indices = set()
    edits = []
    for sign, value in zip(x, row['reading'], strict=True):
        if value != key.setdefault(sign, value):
            raise ValueError(row)
    for part, unit in (('R', 'RADIANS'), ('I', 'INCHES')):
        word = row['number'+part]
        text = row['text'+part]
        start = int(row['start'+part]) - 1
        expected = (word[::-1] if row['order'] == 'reversed' else word) + unit
        op, a, b, changed = difference(expected, text)
        if op != 'exact':
            edits.append((op, part, area(op, changed, len(word)), a, b))
        for pos, value in enumerate(text, start):
            if pos < 0 or pos in indices or value != key.setdefault(y[pos], value):
                raise ValueError(row)
            indices.add(pos)
    charge = sum(fee(tuple(''.join(c for c in s if key.get(c) == letter) for s in (x, y)))
                 for letter in set(key.values()))
    if min(charge, 6) != int(row['skipCap6']):
        raise ValueError((charge, row))
    if len(edits) > 1:
        raise ValueError(row)
    op, part, where, a, b = edits[0] if edits else ('exact', '-', 'none', '', '')
    if (op, part, where) != (row['operation'], row['block'], row['zone']):
        raise ValueError(row)
    return a, b


def check(data, directory):
    changes = proposed(data)
    x, y = (''.join((data / f'raw/{name}.txt').read_text().split()) for name in ('z13', 'z32'))
    rows = load(directory / 'within.tsv')
    if len(set(tuple(row.values()) for row in rows)) != len(rows):
        raise ValueError('Duplicate placements')
    counts, edited = Counter(), Counter()
    for row in rows:
        a, b = inspect(row, x, y)
        cost = int(row['skipCap6'])
        tag = tuple(row[k] for k in ('order', 'reading', 'operation', 'block', 'zone'))
        counts[tag + (cost,)] += 1
        if a:
            edited[tag + (cost, a, b, changes[a, b])] += 1
    for row in load(directory / 'distribution.tsv'):
        if row['reading'] == '*':
            continue
        tag = tuple(row[k] for k in ('order', 'reading', 'operation', 'block', 'zone'))
        for i, column in enumerate(('zero', 'one', 'two', 'three', 'four', 'five', 'more')):
            if i <= 4 or row['operation'] == 'exact':
                if counts.pop(tag + (i,), 0) != int(row[column]):
                    raise ValueError(row)
    if counts:
        raise ValueError(counts)
    with (directory / 'changes.tsv').open('w') as f:
        table = writer(f, delimiter='\t', lineterminator='\n')
        table.writerow(('order', 'reading', 'operation', 'block', 'zone', 'skips', 'from', 'to',
                        'solved_examples', 'placements'))
        for key, count in sorted(edited.items()):
            table.writerow((*key, count))
    print(len(rows), 'verified placements with', sum(changes.values()), 'aligned differences')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('--data', type=Path, default=Path('data'))
    args = parser.parse_args()
    check(args.data, args.directory)
