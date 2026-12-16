from argparse import ArgumentParser
from collections import defaultdict
from csv import DictReader, DictWriter
from itertools import groupby
from math import isclose
from pathlib import Path
from statistics import median

candidate = 'IAMNOTONLYMAN'


def rows(path):
    with path.open() as source:
        return list(DictReader(source, delimiter='\t'))


def identity(row):
    return row['language'], row['context']


def at_least(actual, target):
    return actual >= target or isclose(actual, target, rel_tol=1e-12)


def metrics(row, base):
    won = row['best'] == candidate
    eligible = int(row['eligible'])
    strong = at_least(float(row['best_fraction']), float(base['best_fraction']))
    raw = int(row['better']) > 0 or int(row['ties']) > 0
    ref = at_least(float(row['ref_fraction']), float(base['ref_fraction']))
    mass = float(row['relative_mass'])
    original = float(base['relative_mass'])
    return dict(eligible=eligible, first=won, at_least=ref, any_share=strong, any_raw=raw,
                both=raw and strong, amount=at_least(mass, original),
                excluding=at_least(mass-eligible, original-1),
                size=int(row['texts']) >= int(base['texts']))


def score(folder, actual):
    orders = rows(folder/'relabel.tsv')
    full = rows(folder/'competition.tsv')
    orig = {identity(r): r for r in orders if r['family'] == 'labels' and r['long'] == actual}
    base = {identity(r): r for r in full if r['anchor'] == 'movable' and r['errors'] == '2'
            and r['skips'] == '4' and r['context'] != 'separate'}
    if base.keys() != orig.keys() or len(base) != 4:
        raise ValueError('Missing comparison')
    for key, r in orig.items():
        for name in ('best', 'eligible', 'texts', 'better', 'ties'):
            if base[key][name] != r[name]:
                raise ValueError((key, name))
        for name in ('best_fraction', 'ref_fraction'):
            if not isclose(float(base[key][name]), float(r[name]), rel_tol=1e-12):
                raise ValueError((key, name))
    for family, group in groupby(orders, key=lambda r: r['family']):
        by_model = defaultdict(list)
        sizes = []
        for _, trial in groupby(group, key=lambda r: r['run']):
            trial = list(trial)
            if len(trial) != 4 or {identity(r) for r in trial} != orig.keys():
                raise ValueError('Incomplete results')
            if any(sorted(r['long']) != sorted(actual) for r in trial):
                raise ValueError('Wrong sign inventory')
            sizes.append(int(trial[0]['texts']))
            flags = []
            agree = len({r['best'] for r in trial}) == 1 and trial[0]['best'] != '-'
            for r in trial:
                x = metrics(r, orig[identity(r)])
                by_model[identity(r)].append(x | dict(agree=agree))
                flags.append(x)
            common = {k: all(f[k] for f in flags) for k in flags[0]}
            by_model['all', 'all'].append(common | dict(agree=agree))
            by_model['same', 'winner'].append({k: v and agree for k, v in common.items()} | dict(agree=agree))
        for (language, context), trials in by_model.items():
            counts = {key: sum(r[key] for r in trials) for key in trials[0]}
            yield dict(family=family, language=language, context=context, total=len(trials),
                       typical=median(sizes), **counts)


def main():
    parser = ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('long', type=Path)
    args = parser.parse_args()
    summary = list(score(args.directory, ''.join(args.long.read_text().splitlines())))
    with (args.directory/'relabel-summary.tsv').open('w') as out:
        writer = DictWriter(out, fieldnames=summary[0].keys(), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(summary)


if __name__ == '__main__':
    main()
