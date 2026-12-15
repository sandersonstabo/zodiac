# Do matching columns in Z408 explain the short messages?

**The column overlap does not identify a key.** Under the [planned test](columns-plan.md), Z32 has 15 signs in columns where they appeared in Z408. There are 10.37 on average with the same inventory of signs randomly reassigned. Four of the 15 are precisely the signs shared with Z13 that also appear in Z408. Once we hold the five Z13 links fixed, 20.98% of the remaining reassignments match at least as well. The specific answer depends on which parts of the writing we hold constant.

## The two short messages

For each sign, look straight up its column in the earlier grid, allowing any row. Keep signs with the same frequency in the same class. Within each class, distinguish ASCII capitals from everything else in the [transcription](../data/sources.md). This preserves every repetition pattern. The distinction is a convenient transcription convention. Real sign shapes and handwriting can differ even within a class.

| Text | Earlier grid | Best count | Mean under relabeling | At least as many | Longest exact run at the given offsets |
|---|---|---:|---:|---:|---:|
| Z32 | Z408 | 15 | 10.37 | 3.90% | 1 |
| Z32 | Z340 | 10 | 8.88 | 37.50% | 2 |
| Z32 | Either | 18 | 15.19 | 16.26% | 2 |
| Z13 | Z408 | 4 | 5.17 | 100% | 2 |
| Z13 | Z340 | 5 | 3.96 | 20.83% | 1 |
| Z13 | Either | 6 | 6.17 | 75% | 2 |

Z13 uses the best of five unwrapped offsets, including in the controls. Only 24 relabelings are available there. The Z32 test uses printed columns starting at 1 on each line. Its strongest fraction, 3.90%, is one of six comparisons. A Bonferroni correction across those six gives 23.39%. This only covers this family of comparisons. A cyclic shift by four columns gives 17 matches with Z408. For the two older ciphers in either direction, zero shift also loses to several shifted comparisons. By contrast, the actual offset of Z408's last 18 signs is its sole best shift against the preceding text. See the [full distributions](results/columns/copy.tsv) and [shift results](results/columns/shifts.tsv).

The [counter](../src/columns/copy.py) gives each permissible label assignment a monomial whose exponent is the match count. A subset recurrence computes the permanent of each such matrix. Evaluation in base one larger than the class factorial keeps coefficients from carrying into neighboring powers. Convolution combines the classes. Tests check small instances by explicit permutation.

## What is shared with Z13?

These follow-ups were motivated by the results. All positions in this report start at 1.

| Sign | Z13 positions | Z32 position | Printed column | Matching positions in Z408 | Z408 letter |
|---|---|---:|---:|---|---|
| A | 1, 12 | 9 | 9 | 349 | W |
| M | 8, 13 | 10 | 10 | 231 | H |
| E | 2 | 27 | 10 | 129, 401 | E |
| z | 4 | 29 | 12 | 267 | D |
| [ | 10 | 8 | 8 | Absent | Unknown |

Holding the last two signs fixed, 194 of 2,730 ordered placements of A, E and M put all three in matching columns. The z sign can go in 4 of 11 non-capital singleton positions to match its columns. This gives 776 of 30,030 placements when z is also free. The hook has no possible match anywhere in the earlier message. Allowing it to move independently to a remaining admissible position multiplies both counts by ten. Removing Z408's final 18 signs leaves the observed matches and the [conditional result](results/columns/shared.tsv) unchanged.

Two shared endpoints separated by one or two steps in Z13 supply another check. There are seven ways to preserve at least one pair of each kind, holding the two non-capitals fixed. In three cases all the capitals also match old columns. Using the labels of the current seats, these are AEM, GEX and PEW. All three retain E at 27. The [earlier layout test](layout.md) included a different condition on the columns.

## How much of the old key could carry over?

As a separate exploratory test, keep Z408's values for just the 15 matching signs. Require a single mapping per sign throughout Z32, with no restriction on the reuse of a plaintext letter by different signs. Compare only the positions of two nonoverlapping words. All other letters can be chosen freely.

* With INCHES first, exactly one placement attains the two-disagreement minimum. INCHES starts at 7 and RADIANS at 13. The best attainable text at these sites is INWHESRAGIANS. The mismatches are A at position 9 reading W in place of C and R at position 15 reading G in place of D.
* With RADIANS first, two placements attain three disagreements. They start RADIANS at 13 and INCHES at 21 or 23.
* Keeping only the four matching signs shared with Z13 leaves 58 of the 420 placements exact. This assumes no particular Z13 plaintext. The transferred fragment of Z13 reads `WE.D...H...WH` where dots denote free sites.

These counts measure assignment conflicts. The [postscript](clues.md) might describe how to use information without literally supplying words in the message. The results neither establish key reuse nor exclude a different representation of the units.

## What does the known Z408 ending contribute?

The [older column observation](https://zodiackillerciphers.com/wiki/index.php?title=Solved_408-character_cipher) reports a repeated block in the last 18 signs. The [Zodiac Archive](https://thezodiacarchive.com/findings) also discusses how often a random sequence would contain a match. The choice of comparison matters. Holding the decoded sequence `EBEORIETEMETHHPITI` fixed, only `METH` also occurs as a four-letter block in the preceding text. It appears at positions 128 and 140. Only 128 lines up with its tail counterpart at 400. The signs there are `qEHM`. The same source and target signs run through columns 9 to 12. The content of the tail remains unexplained.

| Choice of signs for each fixed letter | At least 12 column matches | Four aligned signs | Both |
|---|---:|---:|---:|
| Choose uniformly from the letter's observed signs | 4.945% | 1.786% | 0.182% |
| Sample in proportion to earlier usage | 4.475% | 1.613% | 0.158% |
| Rearrange only the signs already used in the tail | 30% | 6.667% | 5.278% |

There are 30 distinct rearrangements of the E signs, six of I, three of T and two of H. Of those 1,080 combinations, 324 meet the column threshold, 72 reproduce the aligned four-sign block and 57 do both. Given the block and these sign counts, the column threshold is met in 57 of 72 cases. Counting the clues as independent would give a misleading figure. These are retrospective [conditional counts](results/columns/tail.tsv). They do not assign a probability to deliberate filler or to any meaning for the letters. The separate relabeling test that ignores the old key gives 6.831% for the column threshold.

The [proposed Z13 alignment](https://zodiackillerciphers.com/wiki/index.php?title=Encyclopedia_of_observations) works at exactly one of six starting points if the three circled signs must be E. The 13 letters beginning at 393 are `EORIETEMETHHP`. The other pairs read E/H, R/H and M/P. Across all six starts the minimum numbers of disagreements are 3, 5, 3, 4, 3 and 5. Among the other [passages](results/columns/alignment.tsv), the three spaced letters are identical at Z408 starts 105, 234 and 236. Each also has three disagreements. No window in Z340's literal reading order has the triple.

## Verification

[Columns](../src/Zodiac/Columns/Statements.lean) specifies the Z408 positions, the shared placement counts, the two spacing lists and both key transfer tests. [Agreement](../src/Zodiac/Agreement/Statements.lean) gives the exact optimal mismatch count for any finite collection of sign and letter pairs. A key is optimal precisely when it selects one of the most common letters seen for every sign. [Tail](../src/Zodiac/Tail/Statements.lean) states the fixed-inventory counts for the specific aligned block and the six alignment minima. The other rows, shift distributions, comparisons against Z340 and rarity estimates are computed separately. See [proof checks](proofs.md).

Run the following from the project root to reproduce the five data tables and the permutation tests.

```sh
python3 -m src.columns.copy
python3 -c 'from src.columns.copy import sensitivity; sensitivity()'
python3 -m src.columns.shared
python3 -m src.columns.tail
python3 -c 'from src.columns.tail import alignment; alignment()'
python3 -m unittest discover -s tests/columns
```
