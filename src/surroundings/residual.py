from argparse import ArgumentParser
from collections import Counter
from csv import DictWriter
from itertools import product
from math import fsum
from pathlib import Path
from string import ascii_uppercase


def frequencies(directory, local):
    training = Counter(ascii_uppercase)
    with (directory/'general-words.txt').open() as stream:
        for i, line in enumerate(stream):
            if i % 97:
                training.update(line.split())
    writer = Counter(local.read_text().split())
    for word in ('INCHES', 'RADIANS', 'IAMNOTONLYMAN', 'IAMNOTONOYMIN'):
        del training[word]
        del writer[word]
    return training, writer


def mass(counts, local, mix):
    books = counts.total()
    letters = local.total()
    return {word: (1-mix)*counts[word]/books+mix*local[word]/letters
            for word in counts.keys() | local.keys() if len(word) <= 6}


def segments(text, weights):
    ways = [1.]
    for n in range(1, len(text)+1):
        ways.append(fsum(ways[i] * weights.get(text[i:n], 0.) for i in range(n)))
    return ways[-1]


def normalizers(weights):
    by_length = [0.]+[fsum(v for w, v in weights.items() if len(w) == n) for n in range(1, 7)]
    ways = [1.]
    for n in range(1, 7):
        ways.append(fsum(ways[i] * by_length[n-i] for i in range(n)))
    return ways


def residuals(language, frequencies, local, mix):
    weights = mass(frequencies, local, mix)
    scale = normalizers(weights)
    cells = [c for c in ascii_uppercase if c not in 'IMNOS']
    for letter in cells:
        if letter == 'T':
            continue
        start = 'S'+letter
        suffixes = ['A'+l+'N'+p+w+letter for l, p, w in product(cells, repeat=3)]
        first = segments(start, weights)/scale[2]
        texts = [segments(t, weights)/scale[6] for t in suffixes]
        last = fsum(texts)
        yield dict(language=language, start=start, writer_local=local[start], books=frequencies[start],
                   possible=len(texts), mass_start=first, mass_tail=last, joint=first*last,
                   complete_book_words=sum(frequencies[t] > 0 for t in suffixes),
                   complete_writer_words=sum(local[t] > 0 for t in suffixes),
                   top_tail=suffixes[texts.index(max(texts))], max_joint=first*max(texts))


def main():
    parser = ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('writer', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    general, local = frequencies(args.directory, args.writer)
    groups = [('book', 0.), ('writer', .25)]
    results = [r for name, mix in groups for r in residuals(name, general, local, mix)]
    with args.output.open('w') as stream:
        table = DictWriter(stream, fieldnames=results[0].keys(), delimiter='\t', lineterminator='\n')
        table.writeheader()
        table.writerows(results)


if __name__ == '__main__':
    main()
