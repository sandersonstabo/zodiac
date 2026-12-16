# A bound that survives compound number words

**I AM NOT ONLY MAN needs at least three substitutions in Z13** if one intact number immediately precedes each intact unit in Z32. The lower bound applies even to compounds made of any positive number of the [29 tokens](../src/Zodiac/Numbers/Statements.lean), including constructions like TWENTYONE, in either unit order. It holds under a common direct substitution, with no limit at all on skipped signs. This conditional result does not establish what the writer chose to encrypt. The [postscript](clues.md) supplies the general subject. The syntax is an assumption.

## Short proof

Suppose Z13 has no more than two discrepancies. Its repeated signs [force two nearest readings](free.md). Either one imposes the following requirements on Z32, with positions counted from one.

| Cell | 6 | 8 | 9 | 14 | 27 | 29 |
|---|---|---|---|---|---|---|
| Required letter | Same as 14 | Y | A or I | Same as 6 | A | N |

Neither phrase fits wholly before 8 or wholly after 27. If both avoid those two cells, they have at most 18 consecutive cells. They require at least 19. Thus one of the phrases covers 8 or 27.

* At 27, A appears only in RADIANS. Two places later the word has I or S. Both conflict with N at 29.
* At 8, Y always ends a number token. None of the number tokens starts with A or I. The only continuation consistent with 9 is INCHES. Its S at 14 forces S at 6. But no token ending in Y has S two places before that Y.

The [grammar proof](../src/Zodiac/Precedence/Grammar.lean) establishes the two spelling properties by induction. The [exclusion](../src/Zodiac/Precedence/Exclusion.lean) uses them together with the lengths. A [witness](../src/Zodiac/Precedence/Minimum.lean) with a repeated number attains three discrepancies, so the bound is sharp. This construction proves existence. It is intentionally indifferent to the meaning of the remaining letters.

This also sets the minimum total number of changes across both messages at three for the single-token experiment without rotation limits. Two are mandatory in Z13. With exactly those two, at least one is mandatory in the long phrases. The [one-change construction](numbers.md) attains that split even at four skips. Abbreviations, fractions, intervening connectors, changed order inside a phrase, nonshared keys or transposition can escape this argument.

## Counting the single-token layouts

[Lean verifies](../src/Zodiac/Precedence/Totals.lean) the counts below, including the reversed control where each number token alone is written backwards. It tests [the three pairs of equal signs](../src/Zodiac/Precedence/Pairs.lean) and proves that consistency suffices to construct a key. The count distinguishes words and starts. A separate [program](../src/precedence/search.hpp) builds assignments directly. Both computations agree.

| Restriction | Forward | Reversed |
|---|---:|---:|
| Long phrases only | 30,058 | 29,966 |
| Also exact NOT and MAN cells | 568 | 634 |
| Same with at most four skips | 75 | 93 |
| Instead allow two changes in the six anchor cells | 15,603 | 15,344 |
| Same with at most four skips | 7,527 | 7,594 |

The [geometry](../src/Zodiac/Precedence/Exclusion.lean) forces the phrases to cover at least one of cells 8 and 27 and one of 9, 10 and 29. Thus at least two of Z13's eight signs already have values in Z32. Two numbers and their units use at most sixteen different letters. [At most six more](../src/Zodiac/Precedence/Enough.lean) are needed for Z13. This leaves four spare letters, enough for every remaining repeated sign and the remaining singletons.

The [assignment table](results/precedence/signs.tsv) reports all five shared signs, including an unassigned category. Before checking skips there are 46,296,828 compatible forward combinations of a layout and a short assignment within two anchor changes, and 48,918,269 in the control. The [independent check](../src/precedence/compare.py) reconstructs the letters at each cell. If u of the two open signs and v anchor signs are still unassigned, and d anchor conflicts have already occurred, the count at exactly e changes is 26ᵘ times the binomial coefficient for choosing e−d out of v, times 25 to that same power. Impossible choices give zero.

## Predicting short phrases

Repeat the [short competition](competition.md) within two changes anywhere and four skips. The number of distinct intended texts falls from 3,425,095 to 429,598 for the forward list and 504,820 for the control. The forward contextual models favor HIM NOT ONLY MAN with 43% to 78% of the retained model weight. That sentence reads awkwardly with the cue. The reversed list also produces strong word sequences. The tests show that forcing plausible vocabulary in one message can select an apparently decisive winner in the other even when the vocabulary itself is wrong.

See [coverage](results/precedence/coverage.tsv), [forward ranks](results/precedence/forward-rank.tsv) and [control ranks](results/precedence/reversed-rank.tsv). In the raw layout files the five characters are E, hook, A, M and crosshair in that order. The first two columns label the number before RADIANS and the one before INCHES. A d column is an exact count of changed anchor letters. Suffix s6 includes six or more skipped signs. The rank tables show −1 for an unrestricted skip count. The reference is absent even without that bound, so the eligible column is essential when reading the counts of better texts.

```sh
for order in forward reversed
do
  OMP_NUM_THREADS=8 build/precedence_census "$order" build/inputs/general-words.txt build/fills/sources.txt "research/results/precedence/$order.tsv" > "research/results/precedence/$order-rank.tsv"
done
python3 -m src.precedence.compare research/results/precedence
```
