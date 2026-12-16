from argparse import ArgumentParser
from collections import Counter
from csv import DictReader, DictWriter
from math import comb
from pathlib import Path
from string import ascii_uppercase

sites = (27, 8, 9, 10, 29)
pairs = ((1, 26), (2, 32), (6, 14))


def count_keys(shared, changes):
    error = sum(x != '?' and x != y for x, y in zip(shared[2:], 'ANN'))
    cost = changes-error
    free = 3+shared[2:].count('?')
    if not 0 <= cost <= free:
        return 0
    return 26**shared[:2].count('?')*comb(free, cost)*25**cost


def interval(word, unit, start, backwards):
    number = word[::-1] if backwards else word
    return dict(enumerate(number+unit, start-len(number)))


def validate(row, backwards):
    a = interval(row['a'], 'RADIANS', int(row['r']), backwards)
    b = interval(row['b'], 'INCHES', int(row['i']), backwards)
    cells = a | b
    if a.keys() & b.keys() or min(cells) < 1 or max(cells) > 32:
        raise ValueError('Outside the allowed positions')
    for x, y in pairs:
        if x in cells and y in cells and cells[x] != cells[y]:
            raise ValueError('Inconsistent repetition')
    seen = ''.join(cells.get(i, '?') for i in sites)
    if seen != row['shared'] or seen[:2] == '??' or seen[2:] == '???':
        raise ValueError('Inconsistent shared signs')
    for d in range(3):
        total = sum(int(row[f'd{d}s{s}']) for s in range(7))
        if total != count_keys(seen, d):
            raise ValueError('Incomplete short key projection')


def read(directory, name):
    with (directory/f'{name}.tsv').open() as source:
        yield from DictReader(source, delimiter='\t')


def write(directory, name, rows):
    items = list(rows)
    with (directory/f'{name}.tsv').open('w') as out:
        stream = DictWriter(out, fieldnames=items[0].keys(), delimiter='\t', lineterminator='\n')
        stream.writeheader()
        stream.writerows(items)


def shared_counts(order, rows):
    for n, (x, site) in enumerate(zip('E[AMz', sites, strict=True)):
        amounts = Counter(t['shared'][n] for t in rows)
        for a in '?'+ascii_uppercase:
            yield dict(order=order, sign=x, long=site, value=a, count=amounts[a], total=len(rows))


def compare(order, rows):
    for d in range(3):
        totals = [0]*len(rows)
        for s in range(7):
            for j, row in enumerate(rows):
                totals[j] += sum(int(row[f'd{e}s{s}']) for e in range(d+1))
            yield dict(order=order, errors=d, skips=s if s < 6 else -1, layouts=sum(t>0 for t in totals),
                       pairs=sum(totals), max_per_layout=max(totals))


def main():
    parser = ArgumentParser()
    parser.add_argument('directory', type=Path)
    folder = parser.parse_args().directory
    signs = []
    totals = []
    for name in ('forward', 'reversed'):
        rows = list(read(folder, name))
        slots = {(r['a'], r['b'], r['r'], r['i']) for r in rows}
        if len(slots) != len(rows):
            raise ValueError('Duplicate layout')
        for row in rows:
            validate(row, name == 'reversed')
        signs.extend(shared_counts(name, rows))
        totals.extend(compare(name, rows))
    write(folder, 'signs', signs)
    write(folder, 'coverage', totals)


if __name__ == '__main__':
    main()
