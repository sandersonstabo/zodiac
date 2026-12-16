# The effect of scoring the repeated five letters twice

**Both models lost NAME when either copy stopped contributing to the score.** The four full searches put the same 13 letters first at one placement. No pair in the first eight of any of the 36 repeat runs contained NAME in X. The experiment holds the assumed key relationships fixed throughout. It tests a potential source of dependence in the language evidence.

## What did the known answers show?

Apply the [boundary experiment](breaks-plan.md) to 273 pairs of 13- and 32-letter passages cut from Z408 and Z340. A correct first place requires both entire strings, including any errors. The selected spans are recorded [by case](results/runs/breaks/selected.tsv). The table shows the [scores](results/runs/breaks/scores.tsv) for the five-letter models. “Edited” covers the 72 cases where at least one hidden position differs from the working normalization. Rank always uses the uncorrected text.

| Model | Boundaries | First | Top eight | First, edited | Top eight, edited | Correct hidden letters out of 2,478 | Median score loss |
|---|---|---:|---:|---:|---:|---:|---:|
| Brown | Continuous | 64 | 148 | 8 | 24 | 2,020 | 3.23 |
| Brown | Outer | 65 | 153 | 8 | 26 | 2,040 | 3.12 |
| Brown | Starts | 68 | 149 | 8 | 24 | 2,011 | 2.52 |
| Brown | Starts and ends | 75 | 160 | 9 | 25 | 2,052 | 2.38 |
| Books | Continuous | 85 | 165 | 12 | 29 | 2,099 | 2.25 |
| Books | Outer | 86 | 172 | 11 | 32 | 2,105 | 2.17 |
| Books | Starts | 87 | 167 | 13 | 32 | 2,098 | 1.71 |
| Books | Starts and ends | 91 | 176 | 13 | 36 | 2,108 | 1.54 |

Adding all boundaries moved 17 cases into first place and six out for Brown. For books the corresponding counts were 18 and 12. The net improvement among the edited cases was just one in each model. The [individual trials](results/runs/breaks/recovery.tsv) reuse passages, with 76 distinct X and 37 distinct Y strings. NAME occurs in none of these true passages or in any first-place X from the eight control runs. The controls can tell us about recovery with spelling errors. They have little power to calibrate selection of this particular word.

## A striking short sequence

Use the [nine disjoint placements](units-window-plan.md), literal INCHES and RADIANS, both historical sign counts, five or six links and the two conventions for absent letters. Use starts and ends at the two terms and the two messages. Repeat with a model trained on X starting after IS. The [first eight pairs](results/runs/breaks/pairs.tsv) in each search give 1,152 entries. Searching the 29 original number words immediately before each term gives 64 occurrences of ONE before INCHES, including repeated outputs, and no other matches. ONE INCHES is awkward. No second number is recovered.

The following placement uses the actual sign counts and five links. INCHES starts at Y12, RADIANS at Y18. Each row wins with and without the IS context.

| Model | X | Y |
|---|---|---|
| Brown | `OVERASANAMEON` | `OLLOWCOMONEINCHESRADIANSGOVERALL` |
| Books | `OVERASANAMEON` | `OLDTOCOMONEINCHESRADIANSLOVERALL` |

The last seven letters of Y read OVERALL. The first five are forced to agree with the start of X. Even the final two Ls have constraints. The last letter equals Y2 and the penultimate position can share its plaintext. Matching X starts and the end of Y cannot be treated as independent discoveries.

## Removing a copy

Follow the [withholding plan](cut-plan.md). No letter or equality is removed from the key. The [scorer](../src/emission/phrases.hpp) omits the specified letters, drops every score across the cut and leaves the exposed side open. In each condition, the two corpora give the same best pair at the focal placement.

| Letters omitted | X | Y |
|---|---|---|
| X1–5 | `SBEFOGOTONEST` | `SMALLCONSTOINCHESRADIANSISBEFORM` |
| Y26–30 | `SAIDONOTORIST` | `SLOWLCARSTOINCHESRADIANSTSAIDOLL` |

See all [288 rescored pairs](results/runs/breaks/cut.tsv). NAME vanished from X even in the top eight at every other placement. The cut can also suppress a meaningful continuation such as ALL. It shows sensitivity to the scoring rule and cannot establish that either candidate is false. The remaining text gives no convincing reason to adopt one.

## How rare is NAME?

At the focal placement, X can contain NAME only at positions 2–5 or 8–11. Both starts would require the same sign to read A and E. Each alone permits 6,552 different X strings. The [counts by offset](results/runs/breaks/name.tsv) treat each distinct X once and separately count all pairs, with no preference for English.

| Condition | Distinct X | With NAME | Distinct pairs | With NAME in X |
|---|---:|---:|---:|---:|
| Both terms at these positions | 88,033,248 | 13,104 | 5,066,029,154,598,240 | 718,955,418,240 |
| Also require X to start OVERA | 2,184 | 12 | 71,574,765,780 | 373,219,725 |

With OVERA fixed, X has the form `OVERA?A?A?EO?`. NAME at eight fixes the letters at 8, 10 and 13 and leaves only X6 free. The proportion rises from about one in 6,718 to one in 182 among distinct X. The words and placement were picked after inspecting the full searches. These fractions cannot be read as a false discovery probability.

The [counting code](../src/runs/fragments.py) intersects the fixed letters with each compatible assignment family. For X, it counts injective choices over a union of products by inclusion and exclusion. For pairs, it sums disjoint full completion counts. The [tests](../tests/runs/test_fragments.py) compare with direct enumeration on overlapping products and a reduced cipher problem. These counts are computational. The [formal projection](projection.md) applies to the union over all placements, a slightly larger set.

## Repeating the comparison

Use the same input tables and masked controls as [the paired search](blocks-controls-plan.md). Build `emission_phrases` and supply the unnumbered [unit families](../src/runs/unrestricted.py). Run `src/runs/spacing.py prepare data build/words research/results/runs/units build/breaks` with Python. For each corpus use span 5 and retain eight literal pairs. On controls, use `edges` with the outer table, then `start` and `edges` with the inner table. On units use `edges` and `cue` with the corresponding unit table. For the cuts, restrict both inputs to ids beginning with 05- and use `omitX` and `omitY` separately. Use the compare, report and cut operations in [spacing.py](../src/runs/spacing.py) to check and combine the output. The final table comes from `python3 -B src/runs/fragments.py data research/results/runs/units build/breaks/name.tsv`.
