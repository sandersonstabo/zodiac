# A 15-letter postscript and a 17-cell first row

The 15 letters of ALONG THE RADIANS end the [July postscript](https://www.zodiackiller.com/LL5HR.html). They fit the second row of Z32 exactly. Reversing that row is interesting because sign C at positions 1 and 26 would become H and sign 9 at 2 and 32 would become A. The choice of suffix and route was exploratory. See the [scope fixed after noticing HA](last-row-plan.md). The [August 1969 scan](https://www.zodiackiller.com/DOZ3HR.html) uses the abbreviation “in.”. This supports testing an abbreviated unit. Both hits require dropping the period. A preliminary reading that treated numerals separated from the word feet by other words as two contiguous measurements was incorrect. No rule depends on those readings.

## Exhausting the exact first rows

Keep all 17-cell forms in both unit orders. There are 304 alphabetic first rows, 558 other rows using marks without digits, and 78,160 rows with digits. Each is distinct. Check both directions for each row independently, leaving the first row ahead of the second. With a deterministic sign-to-character map the complete constraints are equality at the three repeated pairs. Distinct signs can have the same value.

| First row in reading order | Last row in reading order | Projected Z13 | Y rotation blockers | Joint blockers |
| --- | --- | --- | --- | --- |
| HALF RADIAN AND AN IN | ALONG THE RADIANS | `AT?N???N?I?AN` | A | A, N |
| HALF A RADIAN ZERO IN | ALONG THE RADIANS | `IT?N???A?D?IA` | A, R | A, I, R |

Both use the first row forward and second backward. Neither supplies a compelling reason for the writer to repeat the angular unit in the final clause. Both fail complete cyclic rotation on Y alone in this order. After the second 9, other signs for A occur without appearing between the two 9s. A complete cyclic run would have to pass through every such sign between successive uses of 9. Omitting strict cycles leaves both fits.

The [Lean proof](../src/Zodiac/LastRow/Classification.lean) quantifies over the grammar, the two directions and all keys. [The joint proof](../src/Zodiac/LastRow/Shared.lean) excludes complete shared cycles for both exact assignments even under arbitrary permutations of the two decoded sign sets. Reading Y in the declared order, even a single arbitrary substitution of a plaintext character cannot give a fully rotating result. The proof covers a change at an unpaired site too. Complete cycles are a stringent diagnostic with [known false negatives](period-controls.md).

## Allowing one wrong letter

[The table](results/runs/row/cases.tsv) records the original reading if consistent and both minimal ways to fix a lone disagreement otherwise. This is a minimum-repair list. It omits optional changes of unpaired letters in already consistent rows. A positive edit site is 1-based in reading order. The 1,680 histories give 1,429 distinct strings. Restricting changes to the first row leaves 1,658 histories and 1,407 strings. Requiring the parts of X known from the Y key to use letters gives 822 histories, 571 strings and 22 projected patterns. All 1,680 histories fail strict Y rotations in reading order. The [counts](results/runs/row/counts.tsv) also include rejected forms.

## How often could a similar coincidence occur?

* Move only the two second-row partners of C and 9, holding the O pair fixed. Among [210 ordered distinct site pairs](results/runs/row/controls.tsv), 50 admit two or more exact solutions over all four directions and 46 do using just alphabetic forms. The observed sites 9 and 15 in that row give two.
* Keep the actual pair layout and pre-orient the proposed last row. Of [30 shifts and reversals](results/runs/row/turns.tsv), eight give at least two solutions across the two first-row directions, even for letters alone. Starts are zero-based in the oriented string.
* Neither comparison measures the additional freedom to choose the words of the suffix. The count of two is weak evidence even with this one choice fixed.

## Checking the other cipher

Z13 is read in printed order. The shared signs fix seven positions. The unassigned signs N, circled 8 (represented by 0), and K occur two, three and one times. Distinct signs may agree. Each pattern gives exactly 17,576 texts, with 386,672 across disjoint patterns. [Scores](results/runs/row/scores.tsv) separate eight distinct letters from all other completions. [Selected parses](results/runs/row/selected.tsv) keep the early vocabulary within one edit, literal pooled parses and restricted pooled parses within one edit. The early vocabulary contains 599 types. Restricting to at most one word of length one or two, neither exact opening gives an early parse even at one edit. The pooled vocabulary gives 16 and nine literal parses respectively. [Held-out rankings](visible.md) show why vocabulary failure alone cannot settle this.

## Reproduce

Run in the project root with the existing language inputs and CMake build.

```
python3 -B src/runs/row.py data research/results/runs/row
python3 -B src/runs/masks.py expand data research/results/runs/row build/row
OMP_NUM_THREADS=5 build/attestation_grade build/inputs build/outputs/spacing/terms.tsv build/row/all.tsv build/row
python3 -B src/runs/masks.py analyze data research/results/runs/row build/row
```
