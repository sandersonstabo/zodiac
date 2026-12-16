import sys
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from pathlib import Path
from string import ascii_uppercase

from .audit import table, vocabularies
from .sites import Positions, distribution, earlier, partitions, repeats
from .support import LABELS, OTHER, SHORT, SIGNS


def injections(counts, total):
    @cache
    def power(n):
        return sum(f**n for f in counts)

    @cache
    def weight(exponents):
        if not exponents:
            return 1
        n, *rest = exponents
        value = power(n)*weight(tuple(rest))
        for j, m in enumerate(rest):
            merged = rest[:j]+[m+n]+rest[j+1:]
            value -= weight(tuple(sorted(merged)))
        return value

    @cache
    def both(exponents):
        literal = weight(exponents)
        error = 0
        for j, n in enumerate(exponents):
            lower = exponents[:j]+(n-1,)+exponents[j+1:]
            error += n*(total*weight(tuple(sorted(lower)))-literal)
        return literal, error

    return both


def letters(options):
    yield "uniform", Counter(ascii_uppercase)
    for n, length in ((408, 390), (340, 340)):
        raw = Path(f"data/solutions/z{n}.txt").read_text()
        text = "".join(c for c in raw if c in ascii_uppercase)
        if len(text) != n:
            raise ValueError("Unexpected solved length")
        yield "z"+str(n), Counter(ascii_uppercase+text[:length])
    for name, tokens in vocabularies(options.inputs, options.terms):
        counts = Counter()
        for token, n in tokens.items():
            for c in token:
                counts[c] += n
        yield name, counts


def powers(per_sign):
    return {c: 1 if per_sign else SHORT.count(c) for c in SIGNS}


def compute(index, freq, per_sign):
    total = freq.total()
    outside = injections([freq[c] for c in OTHER], total)
    all_letters = injections([freq[c] for c in ascii_uppercase], total)
    code = cache(index.code)
    power = powers(per_sign)
    result = Counter(), Counter()
    expected = [0, 0]
    for parts in partitions(SIGNS, index.groups):
        order = earlier(parts)
        sizes = [sum(power[c] for c in g) for g in order]
        exact, error = all_letters(tuple(sorted(sizes)))
        expected[0] += exact
        expected[1] += error
        active = {(0, index.universe, "-", ()): (1, 0)}
        for g, n in zip(order, sizes, strict=True):
            coeff = [(1 << j, index.masks[g, c], repeats(g) if c == "E" else None,
                      freq[c]**n, n * (total-freq[c])*freq[c]**(n-1)) for j, c in enumerate(LABELS)]
            mask = index.masks[g, "."]
            nxt = {}
            for (used, bits, signs, free), (a, b) in active.items():
                for bit, m, label, p, q in coeff:
                    if used & bit:
                        continue
                    key = used | bit, bits & m, label or signs, free
                    l, e = nxt.get(key, (0, 0))
                    nxt[key] = l+a*p, e+a*q+b*p
                key = used, bits & mask, signs, tuple(sorted((*free, n)))
                l, e = nxt.get(key, (0, 0))
                nxt[key] = l+a, e+b
            active = nxt
        for (_, bits, signs, free), (a, b) in active.items():
            p, q = outside(free)
            key = code(bits), signs
            result[0][key] += a*p
            result[1][key] += a*q+b*p
    if [t.total() for t in result] != expected:
        raise ValueError("Total across unrestricted partitions differs")
    return result


def report(weights, options):
    summary = Counter(base=weights.total())
    for (code, signs), count in weights.items():
        if code & 1:
            summary["exact"] += count
        for sign in signs:
            if sign != "-":
                summary[sign+"_is_E"] += count
        if code & 1:
            continue
        for op, mask, target in options:
            if code & mask:
                summary[op+"_new"] += count
            if code & mask == target:
                summary[op+"_only"] += count
                if signs == "0":
                    summary[op+"_circle"] += count
    return summary


def modes(pair, per_sign):
    yield "literal", pair[0]
    if not per_sign:
        yield "spelling", Counter({k: 325*n+pair[1][k] for k, n in pair[0].items()})


def main():
    parser = ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("terms", type=Path)
    parser.add_argument("sites", type=Path)
    args = parser.parse_args()
    index = Positions()
    population = distribution(table(args.sites), "readings")
    filters = []
    for op in ("replace", "omit"):
        bits = [(v.position, 1 << j) for j, v in enumerate(index.options) if v.operation == op]
        filters.append((op, sum(q for _, q in bits), dict(bits)["I5"]))
    print("source", "unit", "model", "event", "mass", sep="\t")
    for name, freq in letters(args):
        print(name, file=sys.stderr, flush=True)
        for per_sign in (False, True):
            pair = compute(index, freq, per_sign)
            if pair[0].keys() != population.keys():
                raise ValueError("Missing classes")
            if name == "uniform" and (pair[0] != population or any(
                pair[1][k] != n*25*sum(powers(per_sign).values()) for k, n in population.items()
            )):
                raise ValueError("Uniform class mismatch")
            for mode, weights in modes(pair, per_sign):
                for event, mass in sorted(report(weights, filters).items()):
                    print(name, "sign" if per_sign else "position", mode, event, mass, sep="\t", flush=True)


if __name__ == "__main__":
    main()
