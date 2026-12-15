# How much can a single wrong sign explain?

The [comparison plan](misprint-plan.md) separates two mistakes. A spelling change alters one proposed plaintext letter. A sign change replaces one ciphertext symbol while keeping the requested letter in the intended cycle. Both require one fixed key and one cycle per letter, with independently chosen starts. The two mistakes have different consequences even when the lengths stay fixed.

## Known wording

Each entry counts paired excerpts of 13 and 32 signs. Counts are cumulative. The raw text uses the literal decoded letters. Z340 reading order follows the solution and printed order preserves the grid. The solver never receives the key. Ordinary shared substitution fits every literal pair from the same solved cipher exactly.

| Literal text | Pairing | Pairs | Exact cycles | ≤1 spelling | ≤1 sign | ≤2 spelling | ≤2 signs |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Z408 | Adjacent | 346 | 142 | 181 | 222 | 238 | 268 |
| Z408 | Separated | 2,000 | 695 | 928 | 1,231 | 1,255 | 1,539 |
| Z340 reading order | Adjacent | 296 | 0 | 0 | 0 | 0 | 13 |
| Z340 reading order | Separated | 2,000 | 7 | 18 | 35 | 47 | 182 |
| Z340 printed order | Adjacent | 296 | 23 | 44 | 71 | 94 | 116 |
| Z340 printed order | Separated | 2,000 | 120 | 270 | 483 | 578 | 933 |

With separated Z408 pairs, the sign change costs less in 878 cases, ties in 1,121 and costs more once. For Z340 reading order the counts are 1,794, 90 and three, with another 113 undecided because spelling costs above six were capped. For Z340 printed order they are 1,397, 596 and two, with five undecided. Neither type of mistake uniformly covers the other.

Replacing only aligned letters with [editorial suggestions](../data/solutions/edits.tsv) also gives a measurable change. Gaps retain their original timelines. For example, 1,237 separated Z408 pairs contain at least one such change. Allowing one sign change then fits 582 of those pairs and allowing one spelling change fits 418.

| Aligned text | Pairing | Pairs | Exact cycles | ≤1 spelling | ≤1 sign | ≤2 spelling | ≤2 signs |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Z408 | Adjacent | 346 | 130 | 160 | 177 | 209 | 256 |
| Z408 | Separated | 2,000 | 556 | 839 | 1,086 | 1,164 | 1,443 |
| Z340 reading order | Adjacent | 296 | 0 | 0 | 0 | 0 | 6 |
| Z340 reading order | Separated | 2,000 | 5 | 14 | 20 | 28 | 108 |

For the [77 planted shared keys](calibration-plan.md), all 77 pass ordinary substitution and none passes perfect cycles. One requires two sign changes, four require three, 11 require four, 21 require five, 25 require six, ten require seven and five require eight. The 77 independent-key controls need eight to thirteen. These controls have the target repetition structure. They were constructed under substitution, so their behavior under cycling does not measure historical error rates. The solved excerpts overlap as well. These tests measure the ability to recognize supplied text, without searching for the words.

## The short ciphers

The [4,831 fixed-length strings](historical-screen.md) are the length-13 subset of the combined pool. Each number below counts distinct short strings for which at least one compatible assignment exists. The first and third rows overlap. A sign change can be on either side and can use a sign absent from the original.

| Z32 requirement | Exact | ≤1 spelling | ≤1 sign | Either | Both tests |
| --- | ---: | ---: | ---: | ---: | ---: |
| RADIANS before INCHES | 5 | 49 | 99 | 110 | 38 |
| INCHES before RADIANS | 5 | 43 | 105 | 105 | 43 |
| RADIANS before final INCHES | 0 | 1 | 1 | 1 | 1 |
| Final INCHES alone | 1 | 8 | 14 | 14 | 8 |
| 15,653 complete phrases in either specified order, per order | 0 | 0 | 0 | 0 | 0 |
| Four direct long proposals | 0 | 0 | 0 | 0 | 0 |

In the first row the 99 sign-compatible strings give 639 distinct short-string and placement pairs. All 639 have a witness using only original signs. A correction confined to Z13 suffices in 529 pairs, and one confined to Z32 suffices in 270. Both counts include the 20 exact pairs. In the reverse order, 15 of 1,090 pairs need a sign from outside the observed alphabet, but omitting those pairs leaves the same 105 short strings.

The [67 filtered strings](history/filtered.tsv) all pass direct substitution on Z13. Only 14 extend to perfect shared cycles without any clue words. None of the 67 fits the two words, in either order, with at most one sign change or at most one spelling change. This is weak evidence against a historical reading because perfect cycles themselves often fail on known examples. The [four-change mascot result](sign-errors.md) uses a different pool and a specific short reading.

## Reproduction

Run from the project root with the [input tables](historical-screen.md) prepared.

```sh
build/misprints --calibration > build/outputs/misprints-paired.tsv
build/misprints build/inputs build/outputs/misprints-hits.tsv > build/outputs/misprints-screen.tsv
```

The [paired results](results/misprint/paired.tsv) use 7 in the spelling column for seven or more. The sign distances are uncapped. The changed mask uses the low bit for the first short position and bit 13 for the first long position. Extra counts new signs in the selected witness. A different optimal witness may use fewer. The aligned columns have suffix `_a`. Every literal spelling score agrees with the [earlier benchmark](results/repairs-calibration.tsv).

The [summary](results/misprint/screen.tsv) counts pairs, distinct short strings and distinct long forms. For the latter two counts each test is existential over the other side. The [accepted pairs](results/misprint/hits.tsv) use one-based ranks in the lexicographically sorted unions of the fixed-length pools on the respective sides. The short union includes the mascot. The long union includes the suffix, both sets of 210 masks, both complete phrase pools and the four published readings. Dots denote unknown letters. Exact pairs omit redundant changes. Otherwise left and right count distinct position and replacement combinations. Fresh counts combinations with one new sign. Positions and existing are masks of possible sites with and without new signs.

The [complete-text solver](../src/rotation/matching.hpp) fixes each letter's period and relative phase in turn and maximizes retained occurrences by a weighted matching between slots and signs. When two letters claim the same sign, at least one must release all claims to it. Reoptimize that letter and search both branches. An independent [reconstruction](../src/rotation/recognition.hpp) checks each selected witness. The [one-change solver](../src/rotation/neighbors.hpp) tries each of 45 positions against 31 other signs and one new sign. It then tests the unmodified reading on the changed pair. The [Lean reductions](proofs.md) justify the period bound, equality constraints, branching rule and new-sign symmetry. The numerical tables are C++ results. [Full](../tests/rotation/matching.cpp) and [partial](../tests/rotation/neighbors.cpp) tests compare to independent exhaustive searches. A second enumeration by permutations also reproduced each of the 1,779 accepted rows.
