import sys
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from pathlib import Path

from catalog import write
from complete import Frame
from grammar import Span, Term, Wording, links, summaries
from unlink import subsets

from units import angle, distance, locations


def units(f):
    for i, j in locations(angle, distance):
        w = Wording(Span(i, Term("unit", angle)), Span(j, Term("unit", distance)))
        count, example = f.summary(f.pin(w.positions("-")))
        if count:
            x, y = f.read(example)
            if not w.verify("-", y):
                raise ArithmeticError("Unit mismatch")
            yield *w.fields(), "units", *w.facts("-"), count, x, y


def scan(job):
    data, pad, required = job
    f = Frame.load(data, pad, 0, required or "", paired=required is not None)
    mode = "Y" if required is None else required or "-"
    total, example = f.summary({})
    f.read(example)
    rows = (*units(f), *summaries(f))
    records = [(pad, mode, *r) for r in rows]
    groups = []
    for name in ("units", "terms", "adjacent", *links):
        values = [r[-3] for r in rows if r[6] == name or (name == "terms" and r[6] in ("-", "adjacent"))]
        groups.append((pad, mode, name, len(values), sum(values), total))
    return records, groups


def minimal(records):
    all_modes = {}
    paired = {}
    for pad, mode, *r in records:
        key = pad, *r[:7]
        if mode == "Y":
            all_modes[key] = set()
            paired[key] = {}
            continue
        present = mode.replace("-", "")
        all_modes[key].add(present)
        paired[key][present] = r[-3]
    for key, success in all_modes.items():
        fails = []
        for required in subsets:
            previous = [required.replace(s, "") for s in required]
            if required in success:
                if not all(s in success and paired[key][s] >= paired[key][required] for s in previous):
                    raise ArithmeticError("Adding an equality introduced readings")
            elif all(s in success for s in previous):
                fails.append(required or "X")
        yield *key, len(success), ",".join(fails) or "-"


def collect(data, output, workers):
    output.mkdir(exist_ok=True, parents=True)
    records = []
    groups = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for cases, aggregate in pool.map(scan, product([data], (0, 1), (None, *subsets))):
            records.extend(cases)
            groups.extend(aggregate)
    case = "angle_start angle_kind angle distance_start distance_kind distance link"
    failures = list(minimal(records))
    write(output / "placements.tsv", f"pad required {case} leading gap trailing supplied readings x y", records)
    write(output / "totals.tsv", "pad required choice placements readings unconditioned", groups)
    write(output / "excluded.tsv", f"pad {case} allowed minimal_exclusions", failures)


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
