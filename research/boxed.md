# Requiring the signs to fit before choosing words

Under the [four-error hypothesis](sign-errors.md), the spelling-tolerant writer model puts **less** weight on the legal strings than a uniform choice of the hidden letters does in all 19 placements. The strongest ratio is 0.5135. Requiring the two units as whole words changes the result, but the lead then depends heavily on an implausible word sequence.

The [plan](boxed-plan.md) assumes ALFREDENEUMAN in the short message and literal RADIANS and INCHES in the long one. These are guesses. This analysis tests whether the remaining key restrictions help the word model once those guesses and their forced letters have been supplied. It cannot estimate whether those guesses were true.

## A tempting phrase

Two placements put RADIANS first. Both supply UAN at 8–10. Only three additional letters are needed to make YOUAND at 6–11. This comparison conditions on the visible letters in each placement and sums every word division and allowed spelling event. It does not require a space between YOU and AND.

| RADIANS, INCHES | Edges | YOUAND with visible letters only | YOUAND also requiring a legal key using the printed inventory |
|---|---|---:|---:|
| 15, 23 | Clipped | 34.52% | 33.55% |
| 16, 23 | Clipped | 40.78% | 29.46% |
| 15, 23 | Complete | 28.23% | 36.65% |
| 16, 23 | Complete | 36.12% | 27.59% |

The first pair of rows uses the primary spelling-tolerant writer model. In all six combinations of vocabulary and spelling with clipped edges, the extra key constraints lower the probability at both placements. With complete words a modest increase at the first placement appears in all six combinations. Favoring the phrase over three uniformly random letters would give it a large apparent advantage even without any cipher evidence. For example, at 15 and 23 the open probability of 34.52% is over 6,000 times 1/26³. Multiplying that by the extra restrictions' gain of 0.1556 gives about 944. Treating that as a gain for the key would be misleading.

## All placements

Define a row by one set of permitted letters at each of the 32 sites. Its number of different readings is the product of the sizes. Sum over the disjoint rows to get the legal count. The gain compares two fractions.

- The numerator is the sum of word weights of all legal readings divided by that for the same visible letters with no further constraints.
- The denominator is the legal count divided by 26 to the number of unresolved sites.

All factors are exact integers before division. A gain above one means the word distribution favors the added restrictions over uniform letters. A gain below one can also arise from shortcomings of the word model. Ratios at different placements have different conditioning information. The largest is a diagnostic, never a posterior probability of that placement.

| Vocabulary | Spelling | Best clipped gain | R, I | Best whole gain | R, I |
|---|---|---:|---|---:|---|
| Books | Literal | 0.5815 | 19, 11 | 1.206 | 16, 2 |
| Books | Optional error | 0.5368 | 19, 12 | 1.092 | 16, 2 |
| Contemporary | Literal | 0.5807 | 19, 11 | 1.363 | 16, 2 |
| Contemporary | Optional error | 0.5047 | 19, 11 | 1.230 | 16, 2 |
| Writer | Literal | 0.6133 | 19, 11 | 1.673 | 16, 2 |
| Writer | Optional error | 0.5135 | 19, 11 | 1.494 | 16, 2 |

R and I give the one-based starts of RADIANS and INCHES. This table requires the printed sign inventory. Allowing a new sign keeps all clipped gains below one. Complete edges also require the two supplied words to occupy literal tokens. The optional noisy event has 25 × 19 alternatives there, compared with 25 × 32 when any position can change.

At 19 and 11 the best individual path in the primary comparison uses CANADIANS with C changed to R, making RADIANS only part of a word. At 16 and 2 with whole words, the best path reads I INCHES LANDLORD RADIANS SIMILARLY I with the initial L in LANDLORD changed to U. Each emitted reading has about one third of one percent of the legal weight after summing its explanations. These are examples of why a legal path is insufficient.

## Computation and checks

[Rows](../src/boxes/rows.py) uses 3,350 disjoint assignments over 19 placements. When F or M has to appear, split by the first such letter. This gives 10,453 rows for the inventory version and 324 with the additional YOUAND requirement. The [index](../src/spacing/lexicon.hpp) uses machine-word bitsets to find dictionary entries with zero or one violations. With a single violation the number of valid changes is the size of that letter set. With no violations, there are as many changes as there are allowed alternatives across all positions. The latter changes are included in the sum. Any such individual edited path loses to its own unchanged version in the same row.

The [Lean statements](../src/Zodiac/Boxes/Statements.lean) cover these counts, the disjoint sum and the gain comparison. [Tests](../tests/boxes/) compare optimized lookups to full dictionary scans, tiny masked problems to enumerated words and the partition to an independent count. The [assessment](../src/boxes/assessment.py) reconstructs a shared cyclic sign assignment for every selected legal string at exactly four sign changes. All 480 checks passed. The 114 clipped open paths agreed with the earlier searches on emitted string, path weight, summed string weight and total mass. The word and spelling sums are exhaustive. The optimized path gives a lower bound on the best score after summing segmentations for each string.

See the exact totals and derived ratios for [books](results/boxes/book-ratios.tsv), [contemporary](results/boxes/contemporary-ratios.tsv) and [writer](results/boxes/writer-ratios.tsv). The table of YOUAND probabilities divides supplied by open and youand by inventory using total in the [raw writer output](results/boxes/writer.tsv). The ratio tables give youand compared with supplied to isolate the additional key conditions. A replacement sign written as ! uses an extra sign.

With the [word inputs](vocabulary.md) and a release build, run the following. Drop writer for the contemporary combination, then drop the terms argument too for books. Use the corresponding earlier target table and output name.

```sh
mkdir -p build/outputs/boxes
python3 -m src.boxes.rows >build/outputs/boxes/rows.tsv
build/boxed build/inputs build/outputs/spacing/terms.tsv writer <build/outputs/boxes/rows.tsv >build/outputs/boxes/writer.tsv
python3 -m src.boxes.assessment research/results/spacing/writer/targets.tsv <build/outputs/boxes/writer.tsv
```
