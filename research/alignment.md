# Two rows of thirteen and a four-symbol alignment

**Each printed row of Z32 contains exactly 13 signs that occur only once in the whole cipher.** Put those two rows under Z13, rotating Z13 to start at its seventh sign. Four of the five shared signs line up. The fifth, the hook, is one column out.

| Column | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Z13 from position 7 | 0 | M | 0 | `[` | N | **A** | **M** | A | **E** | N | **z** | 0 | K |
| Z32 upper | J | `\|` | # | k | `[` | **A** | **M** | f | 8 | ? | R | T | G |
| Z32 lower | X | 6 | F | D | V | j | % | H | **E** | L | **z** | P | W |

In the [ASCII transcription](../data/sources.md) the vertical bar is one sign, z is the crosshair, 0 is the circled sign and the left bracket is the hook. Compare the [April manuscript](https://www.zodiackiller.com/MyNameIsLetter.html) and [June manuscript](https://www.zodiackiller.com/PLHR.html). Remove Z32 positions 1, 2, 6 and 14 from the top and 26 and 32 from the bottom. This removes both copies of C, 9 and O. Each remaining symbol appears in only one cell. Count columns from one.

Why is the same pattern visible in first-occurrence order? The first copies of C, 9 and O all precede the earliest shared symbol. Keeping those first copies adds three places to **all five** offsets. Rotating Z13 from position four compensates exactly. Counting both patterns as independent coincidences would exaggerate the result. The raw [column and spacing observation](layout.md) also uses much of this same information.

## How much evidence is there?

Suppose the six repeat slots are randomly located with the row break fixed. The chance of four in the upper row is C(17,4) × C(15,2) / C(32,6) = 249,900 / 906,192, about **27.58%**. This split is not particularly rare.

Now fix those six positions and shuffle the five shared labels among the 26 remaining slots, always using distinct slots. For an alignment to count as close, at least four must coincide and the other must be exact or within one neighboring column on a circle. First count rotations, then broaden the allowed search. These are exact frequencies under specified shuffles. I saw the alignment before defining the controls. The figures cannot be read as the probability that the author intended the pattern.

| Search over the same 7,893,600 placements | Alignments tried per placement | At least four | Close | Close fraction | All five |
|---|---:|---:|---:|---:|---:|
| Two rows, rotate Z13 | 13 | 66,560 | 16,016 | 0.203% | 1,664 |
| Also reverse | 26 | 133,120 | 32,032 | 0.406% | 3,328 |
| Any coprime step | 156 | 798,720 | 177,632 | 2.250% | 19,968 |
| Also vary both projections, rotation only | 116 | 578,728 | 166,174 | 2.105% | 19,811 |
| All projections and both directions | 232 | 1,135,477 | 331,757 | 4.203% | 39,618 |
| All projections and coprime steps | 880 | 3,080,697 | 909,823 | 11.526% | 114,497 |

The real placement does not reach all five in any of the 880 tests. Broader projections retain either all signs, first occurrences or last occurrences on each side. Z32 also allows signs present exactly once. Z13 lengths are 13, 8 and 8. Each projected Z32 position indexes the corresponding cyclic Z13 sequence with the chosen offset and step. Adjacency is measured along that traversal. The broader family reflects identifiable choices. Further uncounted ideas and changes of transcription are possible.

Restricted checks in the [full count table](results/alignment.tsv) show the same sensitivity. In the simple rotation test, 633 of 300,300 placements preserving capitals versus non-capitals are close. Holding the two marks fixed gives 6 of 2,730. Permuting the same five occupied slots gives 1 of 120. With the full family these counts become 33,810, 314 and 19. Among the seven placements in the [older two-spacing puzzle](results/gaps.tsv), just one survives even the broad family. That is one selected case out of seven. The original and new tests are correlated.

## Check the narrow result by hand

At a fixed offset, A, E, M, hook and crosshair have 4, 2, 4, 2 and 2 exact slots respectively because each Z13 column occurs on both rows. No two different labels claim the same slot. All five therefore fit in 128 placements. With four fixed exactly, there are 22 remaining slots for the fifth. If the fifth has m exact options, the number of placements missing just it is (128 / m) × (22 − m). Summing and adding back the perfect cases gives 5,120 per rotation.

To count near misses, replace the 22 − m choices with unoccupied slots immediately beside an exact column. For each of the five possible missing labels, the resulting number of placements, summed over the other four choices, is 144, 224, 224, 256 and 256 respectively. For instance, both neighbors of the hook have no other shared match at this alignment, so there are 64 × 4 = 256 ways to miss only the hook by one. There are 1,232 close cases per rotation including the 128 perfect ones.

Two successful rotations would agree on at least three of the five labels. At least one of those three is E, the hook or the crosshair, which occurs only once in Z13. That one label fixes the rotation. Thus the rotation counts are disjoint and 13 × 1,232 = 16,016.

## What does the alignment predict?

Hold out each shared sign's position and pick the rotation with the most matches on the other four. The best rotation is always unique, starting at Z13 position seven. All unoccupied positions among the 26 are eligible. The [predictions](results/strip-predict.tsv) use original one-based Z32 positions.

| Hidden sign | Predicted positions | Actual |
|---|---|---:|
| A | 9, 11, 23, 25 | 9 |
| E | 12, 27 | 27 |
| M | 4, 10, 19, 24 | 10 |
| Hook | 7, 21 | **8** |
| Crosshair | 15, 29 | 29 |

This exercise does not constitute new blind evidence. It exposes the one systematic miss.

## Two failed decoding rules

**Assign one plaintext letter per column.** Start by demanding that the upper and lower singleton rows read the same, without constraining that reading to Z13. The three doubled glyphs remain free. Of 210 placements of RADIANS followed by INCHES with arbitrary other letters, 46 are possible. Now demand each column also read as the aligned Z13 sign and keep each sign consistent. The hook in column five has to equal the N in Z13. This equality absorbs the one-column discrepancy without altering the manuscript. It leaves 302 exact strings in the combined short bank. But across the 210 placements **none now works within two changed letters**. The minimum is three, reached seven times. Of the complete [unit grammar](clues.md) in postscript order, the best of 47,724 phrases still needs 12 edits including a possible gap. See [all minima](results/strip-cost.tsv).

**Treat the 26 signs as a mixed alphabet.** Put A–Z under the singleton signs in row order. This fixes seven positions of Z13 via the five shared identities. Optimize the three remaining distinct signs over all 26³ completions with the [author language score](reuse.md). Then allow 104 orders by varying the starting column, direction, first row and reading across rows versus down pairs. In the first test 1,479 of 2,730 placements of capital labels scored at least as well as the real assignment. With all orders 1,197 did. The [best strings](results/strip-alphabet.tsv) give no readable answer.

The reusable conclusion is an exact structural relationship and a way to reject two interpretations. I did not locate this exact four-sign alignment and count in the prior sources checked, including the [observation index](https://zodiackillerciphers.com/wiki/index.php?title=Encyclopedia_of_observations), [earlier computational report](https://github.com/winchxyz/zodiac-z13-z32/blob/283893b0f6ebf50c8e84f2fa9a45e3311d04c398/REPORT.md) and [separate Z32 investigation](https://explorer.imd.fun/jobs/56d5a596-b2cb-41bc-8448-09176dc07108?steps=round-5). Priority is unverified.

## Proof of the simple rotation count

Lean reads the same two raw files. The [observation and uniqueness proof](../src/Zodiac/Alignment/Uniqueness.lean) identifies the shared slots and the shortage of one column at the hook. It proves that two acceptable offsets share at least one exact match among E, the hook and the crosshair. Such a match determines the offset.

The [population theorem](../src/Zodiac/Alignment/Population.lean) counts ordered draws without replacement. The [blocks](../src/Zodiac/Alignment/Blocks.lean) enumerate by the one possible missing sign, with a separate block for five exact matches. After checking [the counts for offset zero](../src/Zodiac/Alignment/Count.lean), the [census](../src/Zodiac/Alignment/Census.lean) transports each set by a bijection and proves that their union is disjoint. This certifies the first row of the table. The broader search over other projections remains a C++ result.

The [fixed-mark proof](../src/Zodiac/Alignment/Marks.lean) also checks all legal choices of three capital positions with the two special marks fixed. If four signs match, at least one mark must match. They require different shifts, so every capital must match. The six placements below are exhaustive. Each is close and none is perfect. The letters in the right column label the positions that would be given to A, E and M in that order. They say nothing about the original plaintext.

| First sign of Z13 | Triples of positions in Z32 |
|---:|---|
| 6 | MLF, MLH, ELF, ELH |
| 7 | AEM (observed), HEM |

## Reproduction

Run `build/alignment` for the enumerations. The [implementation](../src/alignment.hpp) records matching offsets in bitsets and tests all five possible four-way intersections. The [tests](../tests/alignment.cpp) compare to reading each alignment directly. For the remaining tables use `build/strip build/inputs` with final argument `predict`, `cost` or `alphabet`. [Strip tests](../tests/strip.cpp) check the merging of equalities, hidden symbol predictions, alphabet orderings and masked scores. The [design record](alignment-design.md) separates the initial observation from subsequent checks.
