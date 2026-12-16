# Transferring the Z340 ending to the two short ciphers

One spelling survives a tightly defined test. The [independent controls](transfer-controls.md) find that a unique survivor is fairly common and the implied Z13 text reads poorly. This is a useful test case for a solver. It does not establish a reading of either message.

## Fixed assumptions

Use the [transcribed signs](../data/sources.md), with X = Z13 and Y = Z32. As in the [ending experiment](flips.md), take the last 34 positions of Z340 in their solved order. Remove two physical positions, close the gaps, lay down the 32 signs of Y in printed order and read in the inherited order. Apply the first 13 physical positions of the original template to X, also checking printed X separately.

The [plan](transfer-plan.md) replaces a fixed 15-letter ending with full phrases of the form angle AND distance, distance AND angle, or the same with PLUS. There are 138 wordings per unit. The source texts have 31–33 letters after removing spaces. Permit one substitution, insertion, deletion or adjacent swap in the **letters**, including the option to leave them as they are. A sign always decodes to one letter. More than one sign may decode to a letter.

For the rotation requirement, each letter has its own cycle of distinct signs. X and Y can start at different phases. The cycle length is free. This is a severe condition, as shown by [controls on solved fragments](retention.md). It matters which order is used to test a cycle. The main calculation applies the cycle to the projected Y. The printed-order test is reported separately.

## Counts

The 561 ways to remove two positions give 42 distinct orders of Y and nine layouts of its three repeated pairs. Group by the order of the signs before counting. The three designated alignments are the projections with gaps at 33 and 34, 18 and 34, and 18 and 19. Positions in these notes start at 1.

| Y arrangement | Distinct readings per order, summed | Exact | Strict Y | Strict with printed X | Strict with projected X | Printed Y with printed X |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Left | 392 | 0 | 3 | 0 | 0 | 3 |
| Center | 93 | 0 | 4 | 0 | 0 | 0 |
| Right | 81 | 0 | 2 | 0 | 0 | 0 |
| All orders, including those three | 6,974 | 0 | 126 | 1 | 1 | 9 |

The [7,014 recorded edit paths](results/runs/transfer/histories.tsv) consist of 4,346 additions to the source, 2,438 replacements, 172 deletions and 58 swaps. Equivalent positions within a run of identical letters use a single representative. Some paths reach the same (order, reading). Across orders there are 2,802 different strings, 33 of which pass strict Y at least once.

[Per-order totals](results/runs/transfer/orders.tsv) · [Every assignment and failed letter group](results/runs/transfer/physical.tsv) · [Projected X patterns](results/runs/transfer/patterns.tsv)

## The survivor

```text
Y in print     C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9
Y reordered    9CJ|#O[kMAf8?OGTR6XECH%jVDFLzPW9
Source         SEVENTYFOURINCHESANDEIGHTRADIANS
Literal        SEVENCYFOURINCHESANDEIGHTRADIANS
X in print     AENz0K0M0[NAM    UD?I???O?Y?UO
X reordered    zNEA0K0M[0ANM    I?DU???OY?U?O
```

The C at position 6 is forced by the C in INCHES at 14. The two O signs carry this letter. The 9 signs at 1 and 32 carry S, and the C signs at 2 and 21 carry E. The only routes giving this result omit two cells from the first four, belonging to LIFE in the Z340 ending. All six choices induce exactly the same sign sequence. No primary alignment supports it. Eight radians exceeds one full turn.

The five shared signs A, E, M, `[` and z get U, D, O, Y and I, respectively. Unknowns at repeated positions must agree. For an alphabetic key the [allowed values](../src/Zodiac/Survivor/Statements.lean) are

| X sign | Values |
| --- | --- |
| N | O, Y or one of BJKLMPQWXZ |
| 0 | BJKLMPQWXZ |
| K | ABFGHIJKLMNPQRTUVWXYZ |

The value of 0 must differ from the values of N and K. Fixing 0 leaves 11 choices for N and 20 for K, giving **2,200** completions. Requiring eight distinct letters in X leaves **1,440**. Each permitted key also works for both X orders and for printed X with printed Y. Checking only printed X and printed Y admits eight additional (order, reading) cases. Three of the additional cases arise from the left alignment.

## Proof and alternative tests

[Lean statements](../src/Zodiac/Transfer/Statements.lean) · [Classification](../src/Zodiac/Transfer/Classification.lean) · [Key domains and counts](../src/Zodiac/Survivor/Counts.lean) · [Proof for a copied sign](transferred-errors.md)

Lean verifies that every projected order occurs in the supplied table. It checks repeated letters at the nine possible layouts and uses the conflicts in the [certificate](results/runs/transfer/certificate.tsv) to rule out equal letter assignments. Two adjacent copies of a sign after filtering to a pair forbid sharing a letter with the other sign. There are [16 residual records](results/runs/transfer/fork.tsv). In 15, the three signs k, `[` and z must represent one letter. Their order in Y makes k precede `[`, but in both X orders z precedes `[`. A cycle gives the hook only one predecessor. The final record has explicit witnesses. The table supplies hints. The proof checks the conflicts, the edit coverage, the membership of every possible route and both directions of the key classification.

A separate exact test transfers the word reversal flags to the [4,660 full-length wordings](results/runs/transfer/alignments.tsv). Neither aligning flags at the beginning nor aligning them at the end works. Even allowing all word directions gives only 86 matches among 356,096 histories, covering 12 distinct readings. None passes strict Y, in either reading or printed order. [Word-level matches](results/runs/transfer/word.tsv)

Run `python3 -B src/runs/transfer.py data research/results/runs/transfer`, then `python3 -B src/runs/certificate.py data research/results/runs/transfer`. The Lean target is `lake build Zodiac.Transfer.Classification`.
