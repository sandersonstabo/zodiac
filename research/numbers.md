# Number words beside the units

**One intended pair survives one substitution for the [short candidate](competition.md). The pair leaves 185,220 possible long readings.** The result is conditional on this short key, forward unit words, a shared substitution, at most four skipped signs and two number words immediately preceding their units. No evidence yet establishes those assumptions together.

## What Lean proves

The [list](../src/Zodiac/Numbers/Statements.lean) contains 29 words, zero through twenty, the remaining decades up to ninety and hundred. Each must fit in the consecutive cells preceding its unit, without overlap or wrapping. Ignore spaces and count a changed letter once, wherever the discrepancy originated. The [proof](../src/Zodiac/Numbers/Proof.lean) is a necessity and sufficiency result. In the six placements permitted by [the short key](free.md), no word fits immediately before INCHES. At distance one the only intended word is TWENTY, with actual letters TWESTY. Without a second discrepancy the only word before RADIANS is THREE, at unit start 20. A specific key attains this bound.

The sign O represents S in INCHES, so cell 6 has to be S. Cell 8 must be Y from the short reading. Together with the limits on the use of I, N, M, O and S in the other cells these eliminate the remaining 28 words. One of the 29 is SEVENTY, whose first letter is itself blocked at position 2.

The [rest of the proof](../src/Zodiac/Numbers/Count.lean) gives the entire set, written here with variables in lowercase.

```text
Sx TWESTY INCHES THREE RADIANS AyNuvx
```

Each of y, u and v independently ranges over every capital except I, M, N, O, S. The identical x at both ends has the same exclusions plus T. That gives 20 × 21³ distinct complete texts. None of [these 13 connectors](../src/Zodiac/Numbers/Remainder.lean) can fill the opening exactly. Only A and AT could begin the six-letter remainder.

## Is the fit selective?

I applied the same [test](numbers-plan.md) to every [layout](results/surroundings/numbers.tsv). The counts in the last two columns include only feasible layouts with enough space for both words. One substitution is the total across both words.

| Family | Fits at four skips or less | Also has room | Exact pair | At most one change |
|---|---:|---:|---:|---:|
| A?MNOTONO?MAN | 321 | 249 | 102 | 227 |
| I?MNOTONO?MIN | 3,419 | 1,735 | 2 | 175 |
| Shuffle shared singletons | 11,180 | 5,096 | 0 | 580 |
| Shuffle all nonunit cells | 5,335 | 2,343 | 82 | 621 |

Across placements, 25 of 48 feasible short texts in the A family allow an exact pair. All 48 allow one change. In the I family 2 of 554 allow exact pairs and 114 allow one change. Both exact readings have an awkward double I opening. The actual I-family candidate has one successful placement out of three with enough room. At that placement 580 of 1,820 feasible singleton rearrangements also support a pair within one change. So do 184 of 543 feasible full rearrangements. That comparison includes the actual layout in the singleton set. It cannot establish that the writer used either number word.

The [counting program](../src/surroundings/numbers.hpp) counts a text separately for each compatible intended pair. It adds disjoint parts before counting distinct pairs. The witness count is a text count only when exactly one intended pair survives, as it does here. An early extra empty array entry contradicted Lean. The final list infers its size from the words and the [tests](../tests/surroundings/numbers.cpp) independently expand the small cases, explicitly skipping empty words.

## The remaining eight letters

The [residual test](results/surroundings/residual.tsv) conditions on the intervening 24 letters and their word boundaries. For each opening and six-letter ending use the sum of all independent word segmentations [as before](surroundings.md), with no further changed letter. Compare the mass with 185,220 / 26⁸. The ratios are **0.0198 for books and 0.0140 for the writer mixture**. In both cases an opening of SE carries the most mass. Its leading ending AANDHE illustrates how fluent fragments can score well without making a sentence.

Only SF occurs as a token among the 20 openings in the seven letters. In the [1969 transcriptions](https://github.com/doranchak/zodiac-killer-ciphers/tree/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/docs/letters) four examples precede a newspaper name in the closely related July 31 letters and the fifth precedes POLICE in the October 13 letter. None precedes a number. No allowed ending occurs as a whole token in the writer sample. The book training sample contains 21 such types. These small counts, possible abbreviations, choice of word boundaries and the assumption of exactly spelled units limit what can be inferred.

## Reproduction

```sh
OMP_NUM_THREADS=8 build/surrounding_numbers 1024 > research/results/surroundings/numbers.tsv
python3 -m src.surroundings.residual build/inputs build/fills/writer.txt research/results/surroundings/residual.tsv
```
