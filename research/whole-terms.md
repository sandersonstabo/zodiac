# Can two complete terms fill Z32?

**No exact reading fits. With one edit there are 118 different Z32 strings from 98 source phrases. Every one assigns different letters at positions 9 and 26.** This last difference means the proposed match between the first letter of Z13 and position 26 of Z32 is impossible throughout this family.

The [July postscript](https://www.zodiackiller.com/LL5HR.html) suggests the units. Requiring two spelled-out quantities and a connector to account for every letter is an additional hypothesis. The result leaves open other wordings, punctuation, numerals, different sign readings and different orders.

## Assumptions and proof

Use the [two menus](grammar-plan.md), each with 138 entries, in either order. Join them by AND or PLUS. Ignore spaces. Take zero or one replacement, insertion, omission or adjacent swap in the whole string, including across a word boundary. Allow the edited text to contain an arbitrary character. For plain substitution the repeated signs force only three equalities, with positions numbered from one.

| Sign | Positions |
|---|---|
| C | 1 and 26 |
| 9 | 2 and 32 |
| O | 6 and 14 |

The [formal statements](../src/Zodiac/Whole/Statements.lean) and [count statements](../src/Zodiac/Whole/Enumerations.lean) are independent of the program output. The [alignment argument](../src/Zodiac/Whole/Alignment.lean) tracks each cell through an edit. The [necessary conditions](../src/Zodiac/Whole/Necessary.lean) split by length, retaining only sources that could satisfy all three pairs. Lean checks all choices in [angle-first](../src/Zodiac/Whole/Angles.lean) and [distance-first](../src/Zodiac/Whole/Distances.lean) order.

For those sources a second check replaces the one changed or inserted letter with a blank. Every compatible blank is [forced by its partner](../src/Zodiac/Whole/Forced.lean). There are no unpaired free blanks. The checked [ordered list](../src/Zodiac/Whole/Agree.lean) can be reused by other proofs. The [classification](../src/Zodiac/Whole/Classification.lean) establishes both directions, distinctness, the counts and the disagreement at 9 and 26. The counts include no probability estimate or language ranking.

The [canonical transcription](../data/sources.md) puts the sign A at both X1 and Y9, and C at Y26. Even the single optional equality A = C in the key is impossible, without imposing any sign-inventory sizes, rotations or distinctness on X.

## What the edits do

| Letters in source | Sources tested | Admitted sources | Actual strings | Change |
|---|---:|---:|---:|---|
| 31 | 4,398 | 84 | 90 | Extra letter |
| 32 | 4,660 | 14 | 28 | Replacement |
| 33 | 5,358 | 0 | 0 | Missing letter |

The 98 sources include 33 with the angle first and 65 with the other unit first. There are no adjacent swaps. Every change touches a repeated sign. The [edit table](results/runs/whole/edits.tsv) gives the complete text, source, operation and position.

| Position | Extra | Replaced |
|---|---:|---:|
| 1 | 76 | 0 |
| 2 | 0 | 6 |
| 6 | 6 | 8 |
| 14 | 6 | 8 |
| 26 | 0 | 0 |
| 32 | 2 | 6 |

Of the 76 with an extra initial letter, 68 begin their source with SEVEN or SEVENTY. The other eight begin with SIX. As [proved in Lean](../src/Zodiac/Whole/Leading.lean), the source begins with S and its fifth letter is N. Moving the source right by one place aligns the S with the final plural S and the N with another N at Y14. The first letter itself must equal Y26. It is R in 57 cases. None of this explains why an extra letter would appear there.

## Add Z13

With ordinary homophonic substitution all 118 extend to X. Any assignment to the three private signs works before rotation tests. Requiring eight different letters for the eight X signs leaves 71 readings from 64 sources, 59 with an extra letter and 12 with a replacement. These give 11 patterns on X. The [per-reading table](results/runs/whole/results.tsv) uses a question mark at each private position. Positions with the same sign always share the same completion.

With [variable cycle lengths](floating.md), Y alone leaves 14 readings without failures, another 96 with one failing letter and the remaining eight with two. Using just first occurrences in X with eight different letters gives five, 61 and five. The [full-text test](complete-texts.md) changes these conclusions.

## How ordinary are these counts?

Choose six of 32 positions, then pair them in any of 15 ways. These 13,592,880 layouts keep exactly three doubletons. Count each **source** once if any spelling works. The [distribution](results/runs/whole/distribution.tsv) includes the observed layout.

| Measure | Actual | Median across layouts | Layouts at or below actual |
|---|---:|---:|---:|
| Exact | 0 | 0 | 10,738,980 |
| At most one edit | 98 | 103 | 6,532,990 |
| At most one edit, same pairing order | 98 | 110 | 407,479 of 906,192 |
| At most one edit, no exact reading | 98 | 83 | 6,192,193 of 10,738,980 |

Even with the actual six positions fixed, [14 of the 15 pairings](results/runs/whole/pairings.tsv) admit no exact reading. Zero exact fits is common under this grammar. The comparison does not test the author's intent.

## Reproduction

```sh
python3 -B src/runs/whole.py data research/results/runs/whole
cmake --build build --target run_endpoints test_endpoints
ctest --test-dir build -R runs_endpoints --output-on-failure
OMP_NUM_THREADS=5 build/run_endpoints research/results/runs/whole
PYTHONPATH=src/runs python3 -B -m unittest discover -s tests/runs -p test_whole.py
lake build Zodiac.Whole.Leading
```

The [Python search](../src/runs/whole.py) enumerates literal edits. The [C++ search](../src/runs/endpoints.hpp) uses bit sets over [source phrases](results/runs/whole/phrases.tsv), including all possible locations for a swap. The [direct Python tests](../tests/runs/test_whole.py) and [C++ tests](../tests/runs/endpoints.cpp) use different comparisons. The optimized and scalar layout outputs agreed byte for byte.
