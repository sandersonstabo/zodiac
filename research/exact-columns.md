# What it costs to make the fifth column agree

The printed arrangement has four exact matches in [13 columns](alignment.md). Moving the hook one cell right in Z13 or one cell left in Z32 gives all five, while preserving both [order predictions](ends.md). Both changes are hypothetical. The raw transcripts still have the hook in position 10 of Z13 and position 8 of Z32.

## Can every prediction hold at once?

**No permutation of Z13, retaining the frequency of each sign, makes all five columns agree while satisfying the Z340 and Z32 full-list predictions exactly.** This remains true if we drop the second, reduced order test. Four column matches are possible. The [Lean theorem](../src/Zodiac/Ends/Connection.lean) proves the upper bound and gives an example attaining it.

Here is the obstruction, using only M and E as column matches.

1. The Z340 prediction `AENzMK` requires A before E and E before any M. There is only one E.
2. In the [singleton rows](alignment.md), M is in column 7 and E in 9. If both match after one rotation, M is two places *before* E on a circle of length 13. In reading order it must come *after* E, so E has to be in position 1 or 2. A must precede it. The start must be AE.
3. Alternating ends of the full first-appearance list, starting at the right, now puts A second and E fourth. To give the required sequence of shared signs `[AMEz`, the last two new signs must be M and the hook. The hook doesn't occur in Z340, so M has to be last among the six signs in common with Z340. The prediction ends with K. This is a contradiction.

The same reasoning for the first two steps also applies to the reduced Z32 order. When all five columns and both Z32 orders match, Lean [forces](../src/Zodiac/Ends/Five.lean) rotation 6, the initial AE, closing AM, the crosshair at 4 and the hook at 11.

## Counting what remains

Fill the seven free cells in `AE·z······[AM` with 0, 0, 0, N, N, K, M. There are 420 arrangements. Exactly **164** give both Z32 orders. Of those, **54** come within one adjacent exchange of Z340. Within the 164 this condition is equivalent to **N at position 3**. The [Lean proof](../src/Zodiac/Ends/Spectrum.lean) checks completeness by recovering each arrangement's seven free signs and checking that inserting them gives back the arrangement. The three circled positions have been free throughout.

| Restrictions in addition to unchanged sign counts | Five columns | Also full order | Both orders and five columns | Also near Z340 |
| --- | ---: | ---: | ---: | ---: |
| None | 43,680 | 1,004 | 164 | 54 |
| Circled signs at 5, 7, 9 | 240 | 29 | 5 | 3 |
| Also the hook even | 120 | 0 | 0 | 0 |
| All frequency classes as printed | 0 | 0 | 0 | 0 |

The [C++ census](../src/ends/columns.cpp) visits all 129,729,600 assignments and tests all 13 rotations using bit masks. A separate [Python check](../src/ends/exact.py) starts by forcing all five matches and enumerates the remaining cells. Their counts agree for every combination of the two order tests and the inversion distance to Z340 among five-match cases. The [detailed histogram](results/ends/column-scores.tsv) uses mutually exclusive groups, each the most restrictive one met by an input. The [cumulative table](results/ends/column-totals.tsv) combines the groups. Of the 43,680, exactly 60 have perfect Z340 agreement. All 60 have the reduced Z32 order, none the full one. The [list](results/ends/perfect.tsv) gives these 60 and the 164 with both orders.

Keeping the three circled signs at 5, 7 and 9 leaves the following five solutions to the two Z32 orders and columns.

| Text in the transcription alphabet | Z340 inversions | Cells changed in Z13 |
| --- | ---: | ---: |
| `AENz0K0M0N[AM` | 1 | 2 |
| `AENz0K0N0M[AM` | 1 | 3 |
| `AENz0N0K0M[AM` | 1 | 4 |
| `AEKz0N0M0N[AM` | 4 | 4 |
| `AEKz0N0N0M[AM` | 4 | 5 |

## Change just one pair in one manuscript

We considered all 72 exchanges of different signs in Z13 and all 493 in Z32. Four reach five column matches. All place the hook in the missing column under the original rotation. Only the last loses both order checks. Positions start at one.

| Message | Exchange | What moves | Repeated-sign positions change | Both orders |
| --- | --- | --- | --- | --- |
| Z13 | 10 and 11 | hook and N | Yes | Yes |
| Z32 | 6 and 8 | O and hook | Yes | Yes |
| Z32 | 7 and 8 | k and hook | No | Yes |
| Z32 | 8 and 21 | hook and D | No | No |

Here O is a capital letter and k is the glyph written as lowercase k in the [source alphabet](../data/sources.md). The [exhaustive list](results/ends/swaps.tsv) includes all 565 cases. The [Lean exchange theorem](../src/Zodiac/Ends/Exchanged.lean) classifies the exchanges on Z32 and proves that only the first exchange in Z13 attains five with both orders.

A shared key would let a swap change the pair's language score even when one message by itself cannot distinguish the two positions. In particular the last two rows merely rename two singleton signs of Z32 when that message is viewed alone. The [language controls](neighbor-plan.md) compare these alternatives to the original and to injected errors in fragments with known answers. The [reconstruction](shape-order.md) explains why the four-match observation and the order tests are dependent.
