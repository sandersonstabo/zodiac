# What remains if Z13 is removed?

**ONE INCH AND A RADIAN at Y9–25 survives without any evidence from Z13.** Its apparent uniqueness comes from a narrow wording list, the repeat positions in Z32 and an unusually strong restriction on the signs available for each letter. In [known-answer checks](period-controls.md) that restriction rejects every solved passage with Z32's repeat counts. The result does not establish an intended plaintext.

X denotes Z13 and Y denotes Z32, both in written order. Indices in this report start at one. The [plan](placement-links-plan.md) holds the [grammar](grammar-plan.md) fixed. A letter's signs must be usable in a cyclic order with the number of signs in Z408 and also in another cyclic order with the number in Z340. Each printed sign keeps a single translation. The historical counts constrain the sizes of the cycles, without fixing any translation. Missing letters receive either zero signs or one sign.

## A short proof

Take the two lists of 138 unit phrases and join one from each with AND or PLUS. Use both orders and every starting position where they fit. The [finite count](../src/Zodiac/Local/Budget.lean) gives 75,264 placements.

In Z32, Y6 and Y14 have the same sign, as do Y1 and Y26, and Y2 and Y32. Once a sign repeats in a strict rotation, its letter has gone through a whole cycle. Both historical periods must therefore agree for that letter. Even allowing one sign for absent letters, that leaves only C G J K L M O Q S V X Z. For the observed inventory this is deliberately generous. L, O and S have periods 3, 4 and 4. Checking a single intervening occurrence for L and S suffices here. The proof can ignore the corresponding requirement for O. No repeated sign can mean A, so the four distinct signs available for A in Z408 permit at most four A's overall.

| Necessary conditions added in order | Placements left |
|---|---:|
| Each of Y14, Y26 and Y32 is in the list, and Y6 equals Y14 | 19 |
| If Y14 is L or S, that letter occurs at least once in Y7–13 | 4 |
| At most four occurrences of A | 1 |

The [19 placements](../src/Zodiac/Local/List.lean) all have the distance first. The last four have INCH at Y12–15 and AND A RADIAN at Y16–25. Their prefixes are A HALF, HALF, ONE and AN, giving six, five, four and five A's respectively. For example, the spelling AN INCH AND A RADIAN contributes one A in AN, one in AND, one in A and two in RADIAN. Only ONE fits.

The [six tests](../src/Zodiac/Local/Tests.lean) count the three membership checks separately. [Dropping any one](../src/Zodiac/Local/Irredundant.lean) allows an alternative even with AND fixed and Y1 = Y26 and Y2 = Y32 enforced. This proves each is needed in this particular short argument. The witnesses use arbitrary filler and need not satisfy the full model. [The proof of necessity](../src/Zodiac/Local/Cycles.lean) and [the converse](../src/Zodiac/Local/Classification.lean) connect this simplified argument to the full model.

## Where Z13 actually changes the search

Add X with eight distinct letters on its eight distinct signs and use only the first occurrence of each sign for the rotation on X. Matching printed signs in X and Y already share translations. C, L, P and W in this table are the *printed signs* at Y26, Y28, Y30 and Y31. Each optional link requires the corresponding letter at X1, X3, X5 or X6. The raw E and z supply the two other matches. In the table, CP means matching C and P, so four of the six positions have been imposed.

| Texts and extra links | Unit words | Full terms, observed | Full terms, padded | Completions with AND, observed |
|---|---:|---:|---:|---:|
| Y alone | 39 | 192 | 395 | 628,678,699,950 |
| X and Y | 38 | 166 | 346 | 132,406,660,899,360 |
| C | 15 | 29 | 42 | 20,740,921,555,680 |
| P | 32 | 153 | 302 | 5,832,442,929,672 |
| CP | 9 | 22 | 28 | 909,788,040,720 |
| CLPW | 9 | 22 | 28 | 1,127,579,760 |

The unit column requires RADIANS and INCHES, as in the July letter. Both absent-letter conventions give the same counts. Full terms include those with zero gap and those with an arbitrary gap. The last column counts full Y strings in the first row and distinct (X,Y) pairs below it. Those counts have different units. They describe remaining freedom, not odds of correctness.

I checked all 16 link subsets. Across unit words, terms and 14 connectors, the [minimal exclusions](results/runs/placements/excluded.tsv) contain no multi-link cause. Each lost placement already fails with X alone or with one specific link. For three connector or wording rows across the two conventions, L is sufficient on its own but C and P are each sufficient too. W never eliminates a placement. CP recovers the same set of placements as CLPW throughout this exact search. These last comparisons are program results.

## Reproduction

The [search](../src/runs/placements.py) saves the [total counts](results/runs/placements/totals.tsv), [individual witnesses](results/runs/placements/placements.tsv) and minimal exclusions. Run from the project root.

```sh
python3 -B src/runs/placements.py data research/results/runs/placements 4
PYTHONPATH=src/runs python3 -B -m unittest discover -s tests/runs
```

Every count under CLP and CLPW agreed with the corresponding five and six position searches including all 200 nonempty records. The direct checks in [test_complete.py](../tests/runs/test_complete.py) also cover 128 fixed-text cases and all assignments of missing signs in selected partial keys. The [Lean proofs](../src/Zodiac/Local/Statements.lean) cover placement uniqueness under AND or PLUS. They do not certify the completion counts.
