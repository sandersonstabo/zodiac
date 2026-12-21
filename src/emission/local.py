import math
import sys
from pathlib import Path

from ablation import conditions
from leaders import leaders
from neighbor import altered, alternatives, normalized
from report import read, write


def variants(build, d):
    base = normalized("AENz0K0M0[NAM")
    exact = [
        (
            "language",
            "order",
            "mass",
            "relative",
            "retained",
            "leading",
            "probability",
            "prefix",
            "prefix_probability",
            "ofthe",
        )
    ]
    selected = [
        (
            "language",
            "order",
            "rank",
            "reading",
            "probability",
            "original",
            "original_rank",
            "original_probability",
        )
    ]
    comparison = [("language", "order", "inventory", "exact", "estimate", "rse", "error_in_se")]
    for label in conditions:
        model, mode = label.split("-")
        observations = {}
        if mode == "reset":
            for r in read(d / f"neighbor-target-{model}.tsv"):
                if r["test"] == "short":
                    observations[r["order"], r["inventory"]] = float(r["short_log"]), float(r["short_rse"])
        prior, _, reference = leaders(build / "leaders" / f"{label}.tsv")
        for order in sorted(alternatives(3)):
            name = f"{label}-{order}"
            rows, retained, mass = leaders(build / "local-orders" / f"{name}.tsv")
            if order == "123" and (prior != rows or reference != mass):
                raise ValueError("Different scores for the same short text")
            starts = list(read(build / "local-orders" / f"{name}-open.tsv"))
            top, opening = next(iter(rows)), starts[0]
            ofthe = next((r["probability"] for r in starts if r["prefix"] == "OFTHE"), "")
            exact.append(
                (
                    label,
                    order,
                    mass,
                    mass / reference,
                    retained,
                    top,
                    rows[top][1],
                    opening["prefix"],
                    opening["probability"],
                    ofthe,
                )
            )
            fingerprint = altered(base, [8, 9, 10], order)
            for text, (rank, p) in rows.items():
                if normalized(text) != fingerprint:
                    raise ValueError("Text does not fit the sign order")
                if rank > 100:
                    continue
                assignment = dict(zip(fingerprint, text, strict=True))
                original = "".join(assignment[a] for a in base)
                old_rank, old_p = prior.get(original, ("", ""))
                selected.append((label, order, rank, text, p, original, old_rank, old_p))
            if mode == "reset":
                for inventory in ("z408", "z340"):
                    log, rse = observations[order, inventory]
                    comparison.append(
                        (label, order, inventory, mass, math.exp(log), rse, (log - math.log(mass)) / rse)
                    )
    write(d / "local-mass.tsv", exact)
    write(d / "local-selected.tsv", selected)
    write(d / "local-check.tsv", comparison)


if __name__ == "__main__":
    variants(*map(Path, sys.argv[1:]))
