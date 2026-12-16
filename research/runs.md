# How much of a message could the two readings share?

**Four consecutive letters at most if every letter cycles strictly through its signs. Five at most if one turn can go wrong.** There is a single place to get five, and it forces a spelling with three equal letters immediately followed by two more equal letters. The result applies even to an unlimited alphabet. It constrains this proposed method of enciphering a message. It gives no word, identity or evidence that the method was used.

The [joint work by winchxyz](https://github.com/winchxyz/zodiac-z13-z32/blob/main/REPORT.md) already compares the common signs. [Oranchak on Z408](https://zodiackillerciphers.com/408/key.html) discusses cycling through signs. Here the question is how long the same **plaintext** can be in both messages, allowing completely different written signs. The classifications below are local derivations. I found no prior statement of these exact limits in the material reviewed. The [comparison plan](runs-plan.md) distinguishes the models and which findings motivated the study.

Use the [printed transcription](../data/sources.md) with positions starting at one in each line below. Lean uses offsets starting at zero. Case matters. The three circles in the first line all count as the same sign. The hook is treated as the same sign in both.

```text
AENz0K0M0[NAM
C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9
```

Each sign stands for one letter throughout. Distinct signs may stand for one letter. In the strict model each letter has a circular list of distinct signs. Read just that letter's signs in each message. They have to be consecutive on its list, with different starting points allowed. Under this rule, filtering out some signs throughout a cycle leaves a cycle on the rest. This lets a few printed signs disprove a proposed equality even before other signs have been assigned. Real solved texts have [departures from cycling](lapses.md). The long strict runs here are conditional deductions.

## Strict cycles

The shared pair AM at X12 and Y9 forces an equal pair of plaintext letters under every common substitution. Here X is Z13 and Y is Z32. Whether the two plaintext letters themselves are identical is a separate question. If no two different X signs share a letter, this is the only matching pair of positions under strict cycling.

| Length | Pairs of possible starts before the test | Pairs compatible with strict cycling | Compatible with up to one break |
|---:|---:|---:|---:|
| 2 | 372 | 13 | 135 |
| 3 | 330 | 4 | 35 |
| 4 | 290 | 1 | 8 |
| 5 | 252 | 0 | 1 |
| 6 | 216 | 0 | 0 |

For two letters the [13 possible alignments](results/runs/sites.tsv) give exactly [28 possible sets of simultaneous hits](results/runs/families.tsv). The identifiers in those files start at zero. Six sets are maximal under inclusion. Exactly two reach five alignments, with identifiers 0, 4, 7, 8, 12 or 2, 3, 6, 10, 12. Checking all subsets also gives [47 minimal conflicts](results/runs/incompatible.tsv), each involving just two alignments. The proofs of [limits](../src/Zodiac/Runs/Lengths.lean), [attainment](../src/Zodiac/Runs/Witness.lean) and [classification](../src/Zodiac/Runs/Results.lean) include complete keys realizing the positives.

The only starts for three letters are (1,8), (2,7), (2,9) and (11,8). Only (1,8) can continue for four. It aligns `AENz` with `[AMf`. This forces the letters on A, E and the hook to coincide, and the letters on N and M to coincide. The resulting four letters have repetition pattern AABC. The symbols A, B and C in that pattern denote three different unknown letters.

If X instead uses just one sign per letter, lets Y cycle strictly through its full inventory, and assigns distinct letters to distinct X signs, **twelve** letters can agree. X positions 1–12 or 2–13 can match Y positions 15–26. Neither alignment can continue to thirteen, and they cannot hold together. The [proof](../src/Zodiac/Runs/Twelve.lean) includes both witnesses. The difference comes from letting X repeat a sign without advancing through the other signs used in Y.

## A single broken turn

One letter in one message may restart at any point of its cycle across one cut. The other letters keep their order. The [Lean statements](../src/Zodiac/Runs/Breaks.lean) allow the error anywhere in either message.

The only length-five possibility aligns X2–6 `ENz0K` with Y7–11 `k[AMf`. The key must give equal values to each column below.

| X sign | E | N | z | 0 | K |
|---|---|---|---|---|---|
| Y sign | k | [ | A | M | f |

Every five-letter window in X contains the circled sign 0. Its three appearances in X force it to use a single sign if the cycle is strict. No Y sign is 0. The [cut proof](../src/Zodiac/Runs/Cut.lean) shows why a restart can help only with the Y sign M. With any other partner the projection on the two signs has three consecutive 0s in X. A single cut still leaves two together. With M the sequence is `00M0M`. The cut has to be between the first two circles, after position 5 or 6.

The [remaining equalities and inequalities](../src/Zodiac/Runs/Five.lean) force exactly two patterns for all thirteen letters.

```text
ABCADEDDDCCAD
ABCADBDDDCCAD
```

The two patterns differ only in whether positions 2 and 6 agree. If the interruption is a skipped sign, [Lean proves that the missing sign has to be M](../src/Zodiac/Runs/Restore.lean). Inserting M at either cut works for both patterns. It restores the sequence `0M0M0M` for that letter. This is an implication about a hypothetical skipped turn, with the five aligned letters still evaluated on the printed text.

Eleven of thirteen positions must then use letters with exactly two signs each. The three distinct letters behind A, N and 0 have cycles containing `Az`, `N[` and `0M`. The first two of these return to their first sign and the third does so after the cut. Each cycle is therefore full, even if a key may contain unseen signs. The [proof from actual key tables](../src/Zodiac/Runs/Eleven.lean) gives the eligible sets D F H for Z408 and B P W Y for Z340. The intersection is empty. There are 474 possible short readings with the first counts and 3,360 with the second. These use the published key counts unchanged, including zero for absent letters. Neither test attempts to reuse the entire solved key.

## How much does the printed order matter?

[All 8,528 window tests](results/runs/windows.tsv) cover widths 2 through 13 in four layouts. The near-hook changes use the [exchange definitions](neighbor-plan.md). Neither exchanging X10 and X11 nor changing X9–11 from 123 to 312 removes the strict four-letter alignment. Both remove the single-break five. Exchanging Y7 and Y8 eliminates even the strict four. With the printed order, using different cycle orders on the same inventory gives the same strict and single-break counts through five. For the full thirteen letters, at least four broken turns are needed with common order. There are two places to achieve that minimum, Y15 and Y17, and at least thirteen skipped signs are required if skipped signs are minimized separately.

The [cost table](results/runs/costs.tsv) gives cumulative counts for up to one, two and three breaks. The restricted model omits alignments that would assign the same letter to distinct X signs. Its possible column counts the remaining alignments. The letters in witness columns stand for arbitrary labels.

For a proposed alignment take the transitive closure of the equalities. A break is any transition to a sign other than the immediate successor. Counting skipped signs charges separately for each sign passed over. For skipped signs, projection onto each required group can only reduce cost, and each skipped sign is counted in at most one projected group. The bounds can be attained by keeping these groups apart. A position-based subset optimization minimizes cost within a group. For each directed transition, take the difference of the two ranks minus one, adding the cycle length for a backward transition or a loop.

For breaks a single jump can affect several projections. Keeping the groups separate overstates the minimum in 832 of the 2,132 printed alignments. The [break search](../src/runs/breaks.py) therefore tries mergers of the groups that require breaks. A zero-cost group can be separated by projection without increasing the cost. In each merged group it maximizes the weight of observed successor edges retained in a cycle. It branches at competing successors or predecessors and removes a least-weight edge from any remaining cycle that leaves out signs. The remaining paths can be joined. The program remeasures the resulting cycles. Tests include exhaustive comparisons on small alphabets.

## Distinct readings and spelling

The [inventory enumeration](results/runs/profile.tsv) assigns actual letters to each pattern. A row counts distinct thirteen-letter strings, allowing more than one key per string. Each letter's capacity is its number of signs in the selected key.

| Requirement | Repetition patterns with free counts | Unrestricted alphabet of 26 | Z408 counts | Z340 counts |
|---|---:|---:|---:|---:|
| At least one strict three-letter alignment | 39 | 4,960,425,600 | 21,336,106 | 3,486,780 |
| Strict four | 3 | 8,611,200 | 15,048 | 17,256 |
| Single-break five | 2 | 8,252,400 | 474 | 3,360 |

The [construction table](results/runs/classes.tsv) records one full set of cycles for each feasible vector of sizes. In its orders column, each dot denotes a distinct unused sign. The construction takes every partition of the required groups touching X. For each proposed size above a group's observed length, a necessary test is whether any one extra sign or unused slot can be inserted. A feasible larger cycle would survive deleting all but one extra sign. In three of the shapes at (2,9) the extra sign must come from Y. Testing only an unused slot would undercount. Full constructions check sufficiency for every size vector that passes. For size vectors with the same short pattern, count assignments of distinct letters in order without replacement. In a union count each combination of pattern and sizes once. Cases a through d follow the three-letter sites in the order listed above.

The [inventory intersection](robust.md) asks which short readings still work under both tables and which allow the same long reading throughout. The [spelling search](runs-language.md) tests these shapes on actual text with up to two edits.
