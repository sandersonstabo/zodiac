# How much do RADIANS and INCHES narrow Z13?

**Corrected 2026-12-15.** Writer scores here use seven 1969 letters. I reran the shortlists, placements and occurrence checks after excluding two Z340 answer transcripts from that input. All four conditional winners remained the same.

Under [ordinary substitution](clues.md), every Z13 key has room for both words in either order. Under the [shared cycling rule](rotations.md), 23,023,311,208 of the 128,970,316,800 eligible Z13 texts admit both words somewhere in Z32. Allowing two spelling changes in the unit words raises that fraction from **17.85% to 70.11%**. These measures give each distinct Z13 text the same weight. They say nothing about how often someone would write it.

This is a follow-up to the [language search](exhaustive.md). The [plan](unit-plan.md) describes how earlier results influenced the test. The two words come from the [July postscript](https://www.zodiackiller.com/LL5HR.html). Testing literal words and testing an interpretation of the subject are different questions.

## Positions

Count from 1. Each word can start in either row and cross the row break. There are 210 placements for each order with no overlap. A text can have several placements. When a row reports both orders, the same Z13 text may use different Z32 completions for each.

| Condition | Ordinary substitution | Flexible shared cycles |
|---|---:|---:|
| Eligible Z13 texts before adding words | 208,827,064,576 | 128,970,316,800 |
| RADIANS first | 208,827,064,576 | 22,780,753,712 |
| INCHES first | 208,827,064,576 | 21,567,962,696 |
| Both orders separately | 208,827,064,576 | 21,325,405,200 |
| At least one order | 208,827,064,576 | 23,023,311,208 |
| Neither order | 0 | 105,947,005,592 |
| Placements that admit at least one short text, forward / reverse | 178 / 172 | 49 / 70 |
| Range of placement counts per text, forward | 17–42 | 0–13 |
| Range per text, reverse | 21–45 | 0–28 |

No single rotating placement works with every eligible text. The most permissive ones each allow 18,966,565,440 short texts, including RADIANS at 12 and INCHES at 19 or 20. The narrowest nonempty one is INCHES at 7 followed by RADIANS at 26, with 6,069. Picking such a narrow placement after seeing the counts supplies no evidence it was intended. See the [full distribution](results/units/population.tsv) and the independent [Lean bounds](../src/Zodiac/Placement/Statements.lean).

## How quickly do errors weaken the test?

Keep every letter of Z13 fixed. Minimize differences across the 13 requested unit letters, allowing either order and all starts. Each key must work on the entire pair. Missing letters, transposition, and [errors in copying cipher signs](misprints.md) are separate problems. Counts above two errors are exploratory.

| Maximum differences | Distinct texts passing | Newly admitted | Share of eligible |
|---:|---:|---:|---:|
| 0 | 23,023,311,208 | 23,023,311,208 | 17.8516% |
| 1 | 54,298,792,541 | 31,275,481,333 | 42.1018% |
| 2 | 90,420,728,132 | 36,121,935,591 | 70.1097% |
| 3 | 114,388,651,995 | 23,967,923,863 | 88.6938% |
| 4 | 125,236,917,069 | 10,848,265,074 | 97.1052% |
| 5 | 128,440,648,555 | 3,203,731,486 | 99.5893% |
| 6 | 128,931,423,234 | 490,774,679 | 99.9698% |
| 7 | 128,970,233,188 | 38,809,954 | 99.9999% |
| 8 | 128,970,316,800 | 83,612 | 100% |

The [integer results](results/units/tolerance.tsv) include counts of alternative conditions. They give a useful warning about plausibility scoring. A rule that accepts any two spelling changes is easy to satisfy. More useful reasons to prefer a particular spelling would include independent recurrence or better recovery on known text.

## The first 1,024 readings of each language search

The writer score mixes general English with the 1969 letter sample. MEIS is the final four-letter context of MY NAME IS in the five-letter model. The left column describes how the **short lists** were created. Each column of counts then requires flexible shared cycles across both ciphers. For historical inventory rows this is an upper bound on what a full inventory constraint on both ciphers could accept. For substitution lists, some readings violate rotation before either unit word is added. Under substitution alone all 1,024 in every row fit exactly.

| Original restriction | Score | Context | First exact rank | Exact | ≤1 | ≤2 |
|---|---|---|---:|---:|---:|---:|
| Substitution | General | None | — | 0 | 127 | 207 |
| Substitution | Writer | None | — | 0 | 158 | 245 |
| Substitution | General | MEIS | — | 0 | 100 | 152 |
| Substitution | Writer | MEIS | — | 0 | 94 | 145 |
| Flexible cycles | General | None | 891 | 1 | 236 | 410 |
| Flexible cycles | Writer | None | — | 0 | 286 | 454 |
| Flexible cycles | General | MEIS | 653 | 2 | 191 | 307 |
| Flexible cycles | Writer | MEIS | — | 0 | 187 | 287 |
| Z408 inventory | General | None | 3 | 318 | 722 | 1,019 |
| Z408 inventory | Writer | None | 11 | 335 | 739 | 1,022 |
| Z408 inventory | General | MEIS | 4 | 338 | 762 | 991 |
| Z408 inventory | Writer | MEIS | 7 | 390 | 826 | 1,003 |
| Z340 inventory | General | None | 12 | 80 | 681 | 1,020 |
| Z340 inventory | Writer | None | 10 | 140 | 550 | 1,024 |
| Z340 inventory | General | MEIS | 95 | 44 | 614 | 1,019 |
| Z340 inventory | Writer | MEIS | 21 | 106 | 543 | 1,024 |

The [minimum-cost theorem](../src/Zodiac/Placement/Costs.lean) fixes 14 specific readings and proves the cost in each direction by matching lower bounds to explicit full keys. SOUGHTHEHOUSE and SOUTHTHEHOUSE need at least four changes with RADIANS first and three in reverse. In each, the circled sign represents H. Its isolation prevents any H from appearing in Z32. The repeated A and M also limit S and E to the shared signs. CHIEFOFAFRICA and INTHEDESERTIS each cost five in both directions. Their occurrence in general writing cannot by itself resolve those conflicts.

## Searching again with the words required

An exploratory run imposes exact movable units before selecting the top 1,024 from the entire flexible space. Without context the general and writer scores choose BILITYTOTELBO and YELLONOTONLYT. With context they both choose PERIODOROURPR, which fits six forward placements and no reverse placement. Both then choose PERSONOROURPR and YELLONOTONLYT. These strings illustrate how a local language score can reward short familiar runs that do not make a complete thought.

The [four lists](results/units/conditional.tsv) contain 2,371 distinct readings. They share 207 across all four lists. None occurred in the [training streams](results/units/conditional-occurrences.tsv). The extra constraint does change the answer. It gives no independent reason to accept any winner.

## Checks and reproduction

Run `build/population`, `build/unit_tolerance` and `build/conditional_rank build/outputs/exhaustive` from the project root after preparing the [scores](exhaustive.md). Feed column 4 of target.tsv, column 6 of loose.tsv and column 4 of conditional.tsv, omitting the headers, to `build/readings` as one reading per line. Its [results](results/units/placements.tsv) cover 10,780 distinct readings in each order. The columns exact, one, two and more count placements in disjoint cost bands. The witness is a constructed completion. Its filler is unconstrained. Use the last batch alone with `build/occurrences build/inputs` for the separate occurrence table.

* The [placement calculation](../src/units/placements.hpp) tests which sign groups can share a cyclic list. The short signs admit 43 nonempty groups and 230 partitions. Each of the nine distinct unit letters is assigned separately. Other letters are interchangeable for this question. Choosing r different ones contributes the falling factorial of 17 with r factors. Grouping them avoids walking every plaintext.
* The [independent solver](../src/units/readings.cpp) checks all 420 placements on every reported candidate against explicit letter constraints, with the full short text locked. It compares exact feasibility before recording any minimum.
* The [error calculation](../src/units/tolerance.hpp) omits k of the 13 observations, eliminates duplicates and discards a condition whenever a less restrictive one admits all of its assignments. For each partition, it counts assignments accepted by **any** remaining condition once. The [small alphabet tests](../tests/units/tolerance.cpp) compare with direct minimum-error enumeration.
* [Lean](../src/Zodiac/Partial/Statements.lean) proves the omission rule including repeated observations. It also proves the extension rule for consistent distinct-sign masks covering Z13 with at most 23 bindings. For the full joint test there are at most eight old signs and 13 more observations. Three unused letters always suffice for a completion. These are proofs of the mathematical reductions. The large table totals were computed in C++.
