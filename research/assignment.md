# What the July clue would cost under reused groups

The [July words](clues.md) are a clue to the subject. The writer could paraphrase them or give a different kind of answer. This test asks how much spelling flexibility is enough **if** the wording resembles the specified phrases. It gives exact minima, independent of how well a search finds English.

## Whole groups

Assign a new letter to each old group of signs. A sign missing from the old key gets its own freely chosen letter. In the relaxed test different groups may also merge. The stricter test requires distinct old groups to keep distinct values. Count a substitution as one change. A 31- or 33-letter phrase also needs one insertion or deletion and we check every position for it. No other gaps are allowed.

| Test in printed order | Number of texts | Z340 relaxed / distinct | Z408 relaxed / distinct |
|---|---:|---:|---:|
| RADIANS then INCHES, all other positions unknown | 210 | 0 / 1 | 0 / 1 |
| Same with INCHES at the end | 20 | 1 / 2 | 2 / 3 |
| Full wording, postscript order | 47,724 | 9 / 10 | 7 / 8 |
| Full wording, reversed unit order | 47,724 | 8 / 10 | 7 / 9 |
| Four distinct [published direct texts](historical-screen.md) | 4 | 9 / 13 | 9 / 11 |

For the two full lists combined, the [20 route pairs](results/assignment.tsv) give an overall minimum of seven in the relaxed model. With distinct letters the minima are ten under Z340 and eight under Z408. Each is already a lower bound for the two-message problem. Adding a short candidate cannot erase a contradiction internal to the longer one.

The masks constrain only the two unit words. In Z13, 50 of 4,833 candidate strings agree with the distinct groups from Z340 and 285 with those from Z408. That comparison alone cannot select a name.

## Just the three pairs that persisted

Require the [three intact pairs](overlap.md) to agree. Discard all other information from the old keys. The 210 masks now include 78 that work on Z32 alone. Of those, 51 work with at least one short candidate. Every one of the 4,705 exact short strings finds a partner. Narrowing to the ending leaves the same three short strings seen without the extra constraints. The loose textual hint is insufficient.

The full phrase test behaves differently. No printed-order phrase fits even by itself within one change in either unit order. The postscript order has 16 candidates at two changes but none works with any of the short strings at that budget. Reversing the units gives 21 at two changes, three with a shared short reading. All three require ASSUME, one gap at position 27, and disagreement in the # and % pair. All three use the same mechanically generated short signature INNNI in A, E, M, hook, crosshair order. They therefore depend on imputing N at the gap. No other route pair in the test yields a match within two changes. No manuscript evidence supplies the extra N. See the [pair counts](results/pairs.tsv).

## How to check

Run `build/assignment build/inputs` and then add `--pairs` for the second table. The [assignment algorithm](../src/assignment.hpp) counts observed letters by group. With merging allowed, retain the largest count in each row. With distinct letters, find a maximum-weight assignment of rows to different letters. Subtract retained counts from the number of observed letters. Unseen positions impose no cost. The [tests](../tests/assignment.cpp) check this against direct enumeration, including wildcards and gaps. The three-pair model replaces % with #, k with P and X with T and runs the [shared-key comparison](coupling.md). None of the six merged signs occurs in Z13.
