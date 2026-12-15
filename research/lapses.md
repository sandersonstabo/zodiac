# When a spelling change helps the sign sequence

The first two sections of Z408 favor correcting both occurrences of MOAT to MOST and keeping ANAMAL. Treating every dictionary correction alike loses information about how the signs follow each other. This result depends on a fixed key, a fixed list of proposed changes, and the assumption that each letter uses its signs in a repeating order.

[Oranchak's analysis](https://zodiackillerciphers.com/408/key.html) already uses this idea on individual words, including ANAMAL. [Earlier discussion](https://forum.zodiackillerciphers.com/community/zodiac-cipher-mailings-discussion/z408-encryption-mistakes-a-deep-dive/) also compares these discrepancies. Here the question is what **every best combination** of corrections and sign orders entails, including all ties and the effect of charging a price for each change. The [test plan](lapses-plan.md) records the choice of sections and the related concentration check.

## What is being counted?

For each of the eight one-letter differences in the first 272 signs, keep the literal reading or advance the cycle of the proposed replacement letter instead. In the latter case allow the sign at that position to be wrong. That sign consumes a slot in the replacement cycle, but contributes no further error. A gap in a conventional spelling leaves the literal timeline intact.

For each letter, try all orders of the distinct signs assigned to it by the [Z408 key](../data/solutions/z408-key.tsv), starting at the first occurrence. Count a deviation wherever an unaltered sign differs from the sign scheduled in that slot. Minimize their sum across letters. Each changed site carries a separate price. A price of one makes all wrong signs equally expensive. A price of zero asks how much of the remaining stream each choice explains.

## What the first 272 signs force

Keeping every letter gives 50 deviations in the best order. Allowing the eight sites to change freely gives a minimum of 16. Twelve are outside the six letters touched by the edits, two under D and ten under L. The other four are under A in the optimal reading with the fewest changes. The table compares the **whole** stream after fixing just one decision and optimizing all others at zero price.

| Position | Literal → proposed | Best if kept | Best if changed | Decision among all best fits |
| ---: | --- | ---: | ---: | --- |
| 98 | MOAT → MOST | 26 | 16 | Change |
| 108 | DANGEROUE → DANGEROUS | 34 | 16 | Change |
| 111 | ANAMAL → ANIMAL | 16 | 31 | Keep |
| 147 | MOAT → MOST | 22 | 16 | Change |
| 229 | IATHAE, A → S | 16 | 16 | Either |
| 233 | IATHAE, E → T | 23 | 16 | Change |
| 263 | PARADICE → PARADISE | 16 | 16 | Either |
| 265 | SND → AND | 16 | 16 | Either |

The three optional decisions have **seven** optimal combinations. Changing the C in PARADICE requires changing 229, 265 or both. The other six-letter orders cannot be rearranged to rescue the eighth combination. This is why a dictionary choice in one word can affect an inference about another word.

Every optimum uses the same six orders, written with the source's [case-sensitive sign IDs](../data/sources.md). They are A → `GSl8`, C → `e`, E → `ZpW+6NE`, I → `9PUk`, S → `F@K7` and T → `HI5L`. At each slot of each order the indicated sign has a strict majority of the surviving observations. This fixes the following predictions even across the seven-way tie.

| Position | Printed sign | Scheduled sign |
| ---: | --- | --- |
| 98 | `8` | `7` |
| 108 | `E` | `F` |
| 147 | `8` | `7` |
| 233 | `N` | `H` |

These are fitted predictions inside known text. The sign ID `8` here is distinct from the circled mark transcribed as `0` in Z13. Numerical closeness in an ASCII transcription has no cryptographic meaning.

## Sensitivity to the cost of a changed site

Let t be a positive rational price in units of one ordinary deviation. There are only four lines on the lower envelope of the total cost. At a shared endpoint both adjoining rows win. Elsewhere the winning set of sites is unique. No price makes exactly three changes best.

| Winning range | Positions changed | Total cost |
| --- | --- | --- |
| 0 < t ≤ 6.5 | 98, 108, 147, 233 | 16 + 4t |
| 6.5 ≤ t ≤ 7 | 108, 233 | 29 + 2t |
| 7 ≤ t ≤ 14 | 108 | 36 + t |
| 14 ≤ t | None | 50 |

For exactly 0, 1, 2, 3, 4 changes the smallest residual counts are 50, 36, 29, 23 and 16. At t = 6.5 the three-change cost is 42.5 against 42 on either side. At t = 1 the best count is 20. This fixes only the four changes under these rules. It does not tell us that the writer meant to spell a particular word one way.

## Longer and separate controls

| Cipher, sequence, positions | Literal | Best residual | Fewest changes to reach it | Number of winning sets |
| --- | ---: | ---: | ---: | ---: |
| Z408, printed, 1–272 | 50 | 16 | 4 | 7 |
| Z408, printed, 1–390 | 111 | 65 | 5 | 2 |
| Z340, printed, 1–153 | 32 | 32 | 0 | 4 |
| Z340, printed, 154–306 | 54 | 52 | 1 | 2 |
| Z340, printed, 1–306 | 126 | 121 | 3 | 8 |
| Z340, printed, 1–340 | 144 | 140 | 3 | 4 |
| Z340, reading, 1–153 | 53 | 50 | 3 | 2 |
| Z340, reading, 154–306 | 54 | 52 | 1 | 2 |
| Z340, reading, 1–306 | 136 | 123 | 6 | 1 |
| Z340, reading, 1–340 | 156 | 144 | 5 | 6 |

Using all 390 readable Z408 signs keeps the four core changes and ANAMAL. Both winning sets keep the C in PARADICE and change the I in SLOI. They either change both 229 and 265 or keep both. The final 18 positions were excluded because the intended text is uncertain.

In Z340 positions in the results file identify the edit in reading order, even for a test in printed order. The two possible changes from V to K cannot be represented by a cycle from this fixed key, which has no sign assigned to K. Such masks are marked with a dash. The comparatively large residual in both orders of Z340 is a warning against imposing a perfect rotation on unknown material.

## Concentration by sign

Across 390 letters, the 26 A positions split 8, 7, 6 and 5 among four sign types. All four conventional changes away from A use `8`. Among uniformly chosen sets of four A positions, 125 of 14,950 sets (0.836%) share **some** sign type. Discard either repeated MOAT example and the count becomes 100 of 2,300 (4.35%). The choices of letter and test followed the observation. These counts are descriptive, especially given the repeated word.

The other cases with multiple edits and multiple available signs do not show that concentration. The two E edits in Z408 use different signs, as do the two A edits in Z340. C and V in the Z340 comparison have only a single sign each.

## Checks and reproduction

[The Lean source check](../src/Zodiac/Lapses/Source.lean) reads the raw signs, literal text, fixed key and aligned edits. [Recognition](../src/Zodiac/Lapses/Minimum.lean) and [FullMinimum](../src/Zodiac/Lapses/Other.lean) establish the exact seven-way result. At each slot a rival either uses the reference sign or loses all observations of that sign. This supplies a lower bound for arbitrary orders, which a legal order attains on precisely the specified masks. [Majority](../src/Zodiac/Lapses/Majority.lean) proves the six orders unique and [Forecast](../src/Zodiac/Lapses/Forecast.lean) derives the four predictions. The [price theorem](../src/Zodiac/Lapses/Frontier.lean) needs a sharper bound for small changes and uses the [best sign in each slot](../src/Zodiac/Lapses/Floor.lean) even if the relaxed choices would conflict with one another. See [how to rerun the proofs](proofs.md).

The per-site costs, exactly-three optimum, longer controls and concentration table are computational results. The [C++ assignment solver](../src/lapses.hpp) and an independent exhaustive permutation calculation agreed on all 7,040 rows including infeasible cases. The [decisions](results/lapses/lapses.tsv) column reads left to right in the listed site order. A 1 means change. Letter costs run A through Z. The [concentration data](results/lapses/concentration.tsv) retain the full sign streams and selected signs.

```sh
build/lapses
build/lapses concentration
```
