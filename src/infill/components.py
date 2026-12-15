import argparse
import csv
from dataclasses import dataclass
from pathlib import Path

import numpy as np

from .constraints import BORROW, LETTERS, Row, placements
from .forecast import Predictions
from .passages import fill_order, readable, trials


@dataclass(frozen=True)
class Problem:
    identifier: str
    visible: str
    order: tuple[int, ...]
    truth: str
    require: bool
    rows: tuple[Row, ...]

    def write(self, handle):
        print(self.identifier, self.visible, self.truth, int(self.require), len(self.rows),
              *self.order, file=handle)
        for row in self.rows:
            print(*(sum(1 << (ord(c) - 65) for c in row.choices[i]) for i in self.order), file=handle)


def free(length):
    return (Row((LETTERS,) * length),)


def queries():
    for case in placements():
        name = f"target:{case.radians}:{case.inches}:"
        order = tuple(fill_order([c == "." for c in case.visible]))
        rows = tuple(case.rows())
        require = case.borrow and BORROW.isdisjoint(case.visible)
        yield Problem(name + "open", case.visible, order, "-", False, free(32))
        yield Problem(name + "key", case.visible, order, "-", False, rows)
        yield Problem(name + "inventory", case.visible, order, "-", require, rows)
        phrase = case.constrain("." * 5 + "YOUAND" + "." * 21)
        if phrase is not None:
            yield Problem(name + "youand", case.visible, order, "-", require, tuple(phrase.rows()))


def controls(directory):
    for block in trials(directory):
        for i, row in enumerate(block.inputs):
            name = f"{block.source}:{block.width}:{i}"
            yield Problem(name, readable(row), tuple(block.positions[i, :block.lengths[i]]),
                          readable(block.truth[i]), False, free(block.width))


def prepare(inputs, weights, folder):
    folder.mkdir(exist_ok=True, parents=True)
    models = Predictions(weights)
    names = ("general", "writer", "z408", "z340")
    probes = list(controls(inputs))
    targets = list(queries())
    for model in names:
        if model in ("general", "writer"):
            table = getattr(models, model)
            problems = targets + probes
        else:
            table = models.peer(model)
            problems = [p for p in probes if p.identifier.startswith(model + ":")]
        table.astype("<f4", copy=False).tofile(folder / (model + ".weights"))
        with (folder / (model + ".queries")).open("w") as handle:
            for task in problems:
                task.write(handle)


def table_rows(path):
    with path.open() as handle:
        return list(csv.DictReader(handle, delimiter="\t"))


def evaluate(table, problems, words):
    from .context import conditional
    if len(problems) != len(words):
        raise ValueError("Different numbers of texts and masks")
    depth = max(len(t.order) for t in problems)
    order = np.array([list(t.order) + [-1] * (depth - len(t.order)) for t in problems])

    def encode(word):
        return [ord(c) - 65 if c != "." else 26 for c in word] + [27] * (32 - len(word))

    known = np.array([encode(t.visible) for t in problems])
    truth = np.array([encode(w) for w in words])
    if np.any((known < 26) & (known != truth)):
        raise ValueError("Revealed letter changed")
    scores = np.zeros(len(words), np.int64)
    for level in range(depth):
        rows = np.flatnonzero(order[:, level] >= 0)
        sites = order[rows, level]
        answers = truth[rows, sites]
        probability = conditional(table, known[rows], sites)[np.arange(len(rows)), answers]
        scores[rows] += np.floor(-np.log(probability) * 2**32 + 0.5).astype(np.int64)
        known[rows, sites] = answers
    if not np.array_equal(known, truth):
        raise ValueError("Incomplete reconstruction")
    return scores


def validate(model, tasks, results):
    candidates, scores = [], []
    for record in results:
        task = tasks[record["problem"]]
        for field, value in (("winner", "best"), ("second", "next"), ("truth", "loss")):
            if record[field] != "-":
                candidates.append((task, record[field]))
                scores.append(int(record[value]))
        if record["truth"] != task.truth:
            raise ValueError("Control answer mismatch")
        if record["second"] == "-" or record["winner"] == record["second"] or int(record["best"]) > int(record["next"]):
            raise ValueError("Invalid pair of leaders")
    check = evaluate(model, [task for task, word in candidates], [word for task, word in candidates])
    if not np.array_equal(check, scores):
        raise ValueError(f"Local cost discrepancy in {np.count_nonzero(check != scores)} strings")


def beam_index(folder):
    result = {}
    for r in table_rows(folder / "counts-beam.tsv"):
        problem = f"{r['source']}:{r['width']}:{int(r['index'])-1}"
        result[r["model"], problem, 32] = r
    for r in table_rows(folder / "counts-target.tsv"):
        if r["rank"] == "1":
            problem = f"target:{r['radians']}:{r['inches']}:{r['test']}"
            result[r["model"], problem, int(r["beam"])] = r
    return result


def evidence(case, kind, text):
    from .witness import construct
    key = construct(case, text)
    if kind != "open" and not key:
        raise ValueError("Failed reconstruction")
    if kind in ("inventory", "youand") and not key.local():
        raise ValueError("Unattested symbol")
    if kind == "youand" and text[5:11] != "YOUAND":
        raise ValueError("Missing phrase")
    return key.short if key else "-"


def verify(inputs, weights, folder):
    models = Predictions(weights)
    tasks = {t.identifier: t for t in [*controls(inputs), *queries()]}
    cases = {(str(c.radians), str(c.inches)): c for c in placements()}
    beam = beam_index(weights)
    control_rows, target_rows = [], []
    for model in ("general", "writer", "z408", "z340"):
        peer = model in ("z408", "z340")
        table = models.peer(model) if peer else getattr(models, model)
        label = "counts_peer" if peer else "counts_writer" if model == "writer" else "counts"
        answers = table_rows(folder / (model + ".tsv"))
        expected = {p for p in tasks if not peer or p.startswith(model + ":")}
        if {r["problem"] for r in answers} != expected or len(expected) != len(answers):
            raise ValueError("Missing or duplicate result")
        validate(table, tasks, answers)
        for width in (32, 512):
            rows = [r for r in answers if width == 32 or r["problem"].startswith("target:")]
            if not rows:
                continue
            checks = [tasks[r["problem"]] for r in rows]
            previous = [beam.pop((label, t.identifier, width)) for t in checks]
            winners = [r.get("word", r.get("winner")) for r in previous]
            costs = evaluate(table, checks, winners)
            for t, r, b, old, cost in zip(checks, rows, previous, winners, costs, strict=True):
                if abs(cost / 2**32 + float(b["log_score"])) > 5e-9:
                    raise ValueError("Beam score disagrees with fixed point")
                gap = int(cost) - int(r["best"])
                unique = int(r["best"]) < int(r["next"])
                if gap < 0 or (unique and (gap == 0) != (old == r["winner"])):
                    raise ValueError("Nonoptimal winner")
                if b["certified"] == "1" and gap > len(t.order):
                    raise ValueError("Contradictory certificate")
                parts = t.identifier.split(":")
                base = [label, len(t.order), r["groups"], r["largest"], r["states"], r["winner"],
                        r["best"], r["second"], r["next"], old, cost, gap]
                if parts[0] != "target":
                    source, size, index = parts
                    if int(r["below"]) < 32 and int(r["equal"]) == 0:
                        raise ValueError("Truth is missing from its own score class")
                    control_rows.append([source, size, int(index)+1, b["pattern"], *base, t.truth, r["loss"],
                                         r["below"], r["equal"], b["rank"], b["certified"]])
                else:
                    _, radians, inches, kind = parts
                    case = cases[radians, inches]
                    target_rows.append([radians, inches, kind, width, *base, evidence(case, kind, r["winner"]),
                                        evidence(case, kind, r["second"]), b["certified"]])
    if beam:
        raise ValueError("Unmatched beam results")
    common = ["model", "depth", "groups", "largest", "states", "winner", "best", "runner", "next",
              "beam_winner", "beam_cost", "gap"]
    for name, headers, data in (
        ("controls", ["source", "width", "index", "pattern", *common, "truth", "loss", "below", "equal",
                       "beam_rank", "certified"], control_rows),
        ("target", ["radians", "inches", "test", "width", *common, "short", "other_short", "certified"], target_rows),
    ):
        with (folder / (name + ".tsv")).open("w") as handle:
            writer = csv.writer(handle, delimiter="\t", lineterminator="\n")
            writer.writerow(headers)
            writer.writerows(sorted(data))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("prepare", "verify"))
    parser.add_argument("inputs", type=Path)
    parser.add_argument("weights", type=Path)
    parser.add_argument("output", type=Path)
    options = parser.parse_args()
    {"prepare": prepare, "verify": verify}[options.mode](options.inputs, options.weights, options.output)
