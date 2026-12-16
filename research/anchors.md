# How robust is the NOT and MAN reading?

The [September 2026 preprint](https://zenodo.org/records/22818582) explicitly distinguishes choices from consequences. It places NOT in cells 4–6 and MAN in 11–13. Propagating those letters through repeated signs leaves two cells open. The proposed completion puts I in cell 2 and R in cell 10. I tested the six clues on their own, the eleven propagated letters, and all possible fills under two different models. [Test plan](anchors-plan.md)

**The published completion works under ordinary shared substitution in 47 placements of the two unit words. Under perfect shared rotations it requires at least four changed letters between the two messages.** The difference is evidence about the assumptions. It cannot establish that the writer used or rejected this phrasing.

## Ordinary shared substitution

[Lean proves the exact count](../src/Zodiac/Anchors/Ordinary.lean) for every choice of letters in the open cells. Among 420 nonoverlapping forward placements of RADIANS and INCHES, 98 admit some fill. Thirty-eight admit every fill. For open letters x and y, start with 38.

- Add 6, 9, 7 or 11 for x equal to E, I, N or S respectively.
- Add 7 for y equal to I, or 13 for S.
- Add 1 for EI, SI, ES, NS or IS. Add 2 for SS.

The total over 676 fills is 27,073 placement and fill pairs. The maximum is 64 at SS. With the proposed IR the nine additional placements bring the total to 47. The [prior result](units.md) establishes that 38 placements can extend **any** assignment on Z13, so the existence of many windows gives little support to one particular text.

## Perfect shared rotations

Each letter has a cyclic list of distinct signs and each message can start anywhere on the list. Keep the printed order of both messages. The clue at cell 4 asks for N on the crosshair while cell 13 asks for N on the printed M. Projecting the short cipher onto those signs gives the crosshair followed by two Ms. A fixed cycle cannot do that. This obstruction needs no assumptions about the map or either unit.

If those unit words are imposed, each observed short text gets a second cost, the fewest mismatched letters in the two units over all placements and all extensions. A mismatch is a discrepancy between a demanded letter and a cell. Repeated disagreements with the same sign still count at each observed cell. The bounds hold for arbitrary character values. The counts use A–Z. [Formal definitions](../src/Zodiac/Anchors/Statements.lean) and [proof of attainability and necessity](../src/Zodiac/Anchors/Attain.lean)

| Short evidence | Unit changes allowed | Fewest short discrepancies | Short readings at that new minimum |
|---|---:|---:|---:|
| Six supplied cells | 0 | 2 | 138,614 |
| Six supplied cells | 1 | 1 | 21 |
| Eleven cells after propagation | 0 | 4 | 138,614 |
| Eleven cells after propagation | 1 | 2 | 21 |
| Eleven cells after propagation | 2 | 1 | 552 |
| AIMNOTONORMAN | 0 | 4 | 241 |
| AIMNOTONORMAN | 1 | 3 | 21 |
| AIMNOTONORMAN | 2 | 2 | 42 |
| AIMNOTONORMAN | 3 | 1 | 23 |

Additional unit changes cannot bring any row down to zero. The [C++ census](../src/short/anchors.cpp) reports the joint distribution for each test, with each of the 128,970,316,800 short readings counted exactly once by its minimum unit cost. It uses [the existing decomposition into sets of keys](short-limits.md) and sums the contributions for the two open cells by row and column. A [test on explicit texts](../tests/short/anchors.cpp) independently checks the aggregation. The [histograms](results/anchors/cost.tsv) give the full counts. Lean proves the minima and the counts of 21 and 552 separately from that calculation.

## Two forced windows

There is a useful consequence even without supplying the whole short message. Number cells from one, using the [sign transcription](../data/sources.md).

- **If A means A and the crosshair means N**, the only way to get within one unit substitution is INCHES at 1 and RADIANS at 8. Cell 12 must disagree with the second A in RADIANS. The shared M then means D and the hook means R. [Window theorem](../src/Zodiac/Anchors/Window.lean)
- **If A means A and M means N**, getting within two unit substitutions forces RADIANS at 5 and INCHES anywhere from 12 to 27. The exceptions are the first A in RADIANS and the N in INCHES. The hook must mean I. [Sixteen placements](../src/Zodiac/Anchors/Later.lean)

With one of the six supplied cells allowed to differ and one unit change, the first case gives exactly **A?MNOTODORMAD**, where the second letter excludes D, I, M, O and S. [Proof of all 21 possibilities](../src/Zodiac/Anchors/Family.lean)

With one of the eleven propagated cells allowed to differ and two unit changes, the second case gives exactly **A?M?OTONOIMAN**. The second letter excludes M, N and O. The fourth excludes N and O. The choices vary independently, giving 23 × 24 = **552**. [Proof and common witness](../src/Zodiac/Anchors/Alternatives.lean)

All 552 can use RADIANS at 5 and INCHES at 13. This puts both errors on O at cells 6 and 14. Those two cells demand different values A and N. Merely reassigning O once cannot make them both correct. The shared placement is a mathematical construction and gives no reason to prefer this spelling.

## All two-letter completions

Take the minimum of the total number of short and long discrepancies, counting all thirteen short cells. The [classification](../src/Zodiac/Anchors/Classification.lean) proves both directions and counts all fills.

| Minimum total | Condition on x and y | Fills |
|---:|---|---:|
| 3 | y is R and x avoids DIMOS, or y is I and x avoids MNO | 44 |
| 5 | x is M or O and y is neither I nor R | 48 |
| 4 | All other fills, including IR | 584 |

These distances are conditional on the cipher mechanism. A spelling change, a wrong cipher symbol and a missed turn in a rotation describe different events. The [rotation tolerance results](tolerance.md) motivate checking the last possibility separately.

## Reproduction

```sh
cmake --build build --target short_anchors test_short_anchors
build/test_short_anchors
OMP_NUM_THREADS=4 build/short_anchors > research/results/anchors/cost.tsv
lake build Zodiac.Anchors.Classification Zodiac.Anchors.Ordinary
```
