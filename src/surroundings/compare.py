from argparse import ArgumentParser
from collections import Counter, defaultdict
from csv import DictReader, DictWriter
from math import fsum, isclose, log
from pathlib import Path
from statistics import mean, median

reference = 'IAMNOTONOYMIN'
models = ('book_literal', 'book_edited', 'writer_literal', 'writer_edited')
space = 26**19


def read(path):
    with path.open() as source:
        yield from DictReader(source, delimiter='\t')


def write(path, results):
    rows = list(results)
    with path.open('w') as stream:
        writer = DictWriter(stream, fieldnames=rows[0].keys(), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def joined(directory):
    for raw, score in zip(read(directory/'layouts.tsv'), read(directory/'language.tsv'), strict=True):
        if any(raw[key] != score[key] for key in raw.keys() & score.keys()):
            raise ValueError('Layout alignment failed')
        row = raw | score
        for name in models:
            a = float(row['loose_'+name])
            b = float(row['tight_'+name])
            if not (0 <= b <= a <= 1 and bool(b) == (int(row['count']) != 0)):
                raise ValueError('Unexpected mass')
        yield row


def compare(a, b):
    return a >= b or isclose(a, b, rel_tol=1e-10)


def identity(trials):
    return {q['r']: q for q in trials if q['family'] == 'near' and q['short'] == reference}


def layouts(trials):
    for r, real in identity(trials).items():
        for family in ('singleton', 'outside'):
            samples = [t for t in trials if t['family'] == family and t['r'] == r]
            for model in models:
                for rule, key in [('tight', 'count'), ('loose', 'ordinary')]:
                    def score(x):
                        return float(x[rule+'_'+model])
                    def ratio(x):
                        return score(x)*space/int(x[key]) if int(x[key]) else 0
                    target = score(real)
                    metric = ratio(real)
                    remaining = [t for t in samples if int(t[key])]
                    yield dict(start=r, model=model, rule=rule, family=family, volume=real[key], mass=target,
                               ratio=metric, kept=target/float(real['loose_'+model]),
                               trials=len(samples), feasible=len(remaining),
                               mass_ge=sum(compare(score(x), target) for x in remaining),
                               ratio_ge=sum(compare(ratio(x), metric) for x in remaining))


def summaries(trials):
    by_text = defaultdict(list)
    for t in trials:
        if t['family'] in ('anchor', 'near'):
            by_text[t['short']].append(t)
    for model in models:
        for kind, count in [('tight', 'count'), ('loose', 'ordinary')]:
            field = kind+'_'+model
            def total(text):
                return fsum(float(t[field]) for t in by_text[text])
            best = sorted(by_text, key=lambda t: (-total(t), t))
            for text in best:
                q = by_text[text]
                volume = sum(int(t[count]) for t in q)
                lead = max(q, key=lambda t: float(t[field]))
                yield dict(model=model, rule=kind, text=text, family=q[0]['family'], places=len(q),
                           total=total(text), per=total(text)/len(q), volume=volume, ratio=space*total(text)/volume,
                           retained=total(text)/fsum(float(t['loose_'+model]) for t in q),
                           best_r=lead['r'], best_i=lead['i'], best_mass=lead[field])


def calibrate(trials, planted):
    actual = identity(trials)
    for name in ('z408', 'z340', 'z', 'book'):
        raw = [t for t in planted if t['source'].startswith(name)]
        for start in ['all', *actual]:
            group = [t for t in raw if start == 'all' or t['r'] == start]
            for model in models:
                def score(x, mode):
                    return float(x[mode+'_'+model])
                def ratio(x, mode):
                    return space*score(x, mode)/int(x['volume'])
                def passes(x, mode):
                    ref = actual[x['r']]
                    return compare(score(x, mode), float(ref['tight_'+model]))
                if any(t['volume'] != actual[t['r']]['count'] for t in group):
                    raise ValueError('Wrong reference size')
                yield dict(sample=name, start=start, model=model, trials=len(group),
                           loss=-mean(log(score(x, 'truth')) for x in group)/19,
                           median=median(ratio(x, 'planted') for x in group),
                           shuffled=median(ratio(x, 'shuffled') for x in group),
                           ge_one=sum(ratio(x, 'planted') >= 1 for x in group),
                           wins=sum(score(x, 'planted') > score(x, 'shuffled') for x in group),
                           beats_ref=sum(passes(x, 'planted') for x in group),
                           shuffled_ge_ref=sum(passes(x, 'shuffled') for x in group))


def distinct(path):
    groups = defaultdict(list)
    with path.open() as source:
        for line in source:
            name, _, start, sample = line.split()
            pos = int(start)-15
            for p, run in enumerate((sample[:8], sample[8:8+pos], sample[8+pos:])):
                groups[name, start, p].append(run)
    for (name, start, pos), group in groups.items():
        counts = Counter(group)
        yield dict(source=name, start=start, run=pos, letters=len(group[0]), unique=len(counts),
                   total=len(group), most=max(counts.values()))


def main():
    parser = ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('excerpts', type=Path)
    args = parser.parse_args()
    trials = list(joined(args.directory))
    planted = list(read(args.directory/'planted.tsv'))
    write(args.directory/'contrasts.tsv', layouts(trials))
    write(args.directory/'fills.tsv', summaries(trials))
    write(args.directory/'calibration.tsv', calibrate(trials, planted))
    write(args.directory/'distinct.tsv', distinct(args.excerpts))


if __name__ == '__main__':
    main()
