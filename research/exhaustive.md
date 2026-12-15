# Can a language score identify Z13?

**Corrected 2026-12-15.** The first writer table included two Z340 answer files. The [loader](../src/infill/corpus.py) now accepts seven named letter transcripts totaling 7,362 alphabetic characters. I regenerated every score, control and target search. The earlier figure of six firsts among twelve unseen solved passages with context falls to three. All general-score ranks and target lists were unchanged.

**Even the exact highest score is unstable.** A five-letter model with the context from MY NAME IS picks SOUGHTHEHOUSE under two flexible key rules. It cannot produce that winner under either historical capacity profile. The most persuasive-looking split, SOUGHT THE HOUSE, would require a second T. With the two unit words in Z32, the same reading needs at least [three further letter changes](units.md) under perfect cycles. There is no independent evidence for this reading.

The [initial comparison](exhaustive-plan.md) fixed two old capacity profiles before the target searches. The [follow-up](flexible-plan.md) dropped the old capacities and added the preceding four letters where available. All scores allow any sequence of letters. A possible spelling error is scored in its literal form without a dictionary rejection.

## Do known messages resemble Z13?

Each allowed cipher sign has one fixed letter. For the historical profiles, use the number of signs assigned to each letter in Z408 or Z340 and require cyclic use in reading order. Sign values can change. Z13 contains eight distinct signs, with multiplicities 3, 2, 2, 2, 1, 1, 1, 1. Each of the 706 thirteen-sign windows from the readable parts of the solved ciphers has **more** than eight signs, at least ten in Z408 and nine in Z340. The 18 uncertain ending symbols of Z408 are excluded.

| Solved message | Windows | Fit perfect rotation | Also have a repeat | Lost to overlap | Used |
|---|---:|---:|---:|---:|---:|
| Z408 | 378 | 289 | 106 | 93 | 13 |
| Z340 | 328 | 157 | 71 | 59 | 12 |

For the [first 25 controls](results/exhaustive/controls.tsv), hide five distinct signs, prioritizing repetitions. This hides six letters in 24 windows and eight in one. Other assignments are revealed. To get fully hidden controls, take the held-out Brown and PG19 portions and encode 13-letter windows with the corresponding old capacities. There are 8,109,243 windows per profile. Here are the [census results](results/exhaustive/census.tsv).

| Capacity source | Encodable | Exactly eight signs | Correct multiplicities | Triple at 5, 7, 9 | Both | Used |
|---|---:|---:|---:|---:|---:|---:|
| Z408 | 7,735,987 | 152 | 48 | 179 | 0 | 20 |
| Z340 | 6,994,850 | 276 | 2 | 464 | 0 | 1 |

Zero match the full pattern. The 21 fully hidden strings match only the multiplicities, and all come from books. Seven include variants of the same repeated WIDDY passage. The samples cannot be treated as independent draws from ordinary prose, much less as a population of messages like Z13.

## Recovery with no prefix

General scoring mixes 80% book and 20% Brown transition probabilities. Writer scoring mixes 75% general and 25% 1969 letter estimates. The [score tables](results/exhaustive/scores.tsv) round the negative natural log cost to units of 1/4,096 before summing. Historical means the profile used to construct the control. Flexible requires perfect cycles with no old letter counts. Direct means ordinary homophonic substitution. For each literal answer, report its worst rank among ties, equal to the number of readings strictly better plus all equal. The [original ranks](results/exhaustive/rank.tsv) and [paired recalculations](results/exhaustive/paired.tsv) preserve both counts, total candidates, and individual costs.

| Controls | Score | Key rule | First | ≤10 | ≤100 | ≤1,000 | Median rank |
|---|---|---|---:|---:|---:|---:|---:|
| 25 solved | General | Historical | 2 | 6 | 12 | 19 | 208 |
| 25 solved | General | Flexible | 1 | 3 | 9 | 16 | 244 |
| 25 solved | General | Direct | 1 | 3 | 9 | 16 | 276 |
| 25 solved | Writer | Historical | 2 | 4 | 13 | 19 | 93 |
| 25 solved | Writer | Flexible | 1 | 3 | 9 | 18 | 199 |
| 25 solved | Writer | Direct | 1 | 3 | 8 | 18 | 287 |
| 21 books | General | Historical | 7 | 11 | 11 | 12 | 6 |
| 21 books | General | Flexible | 0 | 4 | 6 | 8 | 417,118 |
| 21 books | General | Direct | 0 | 3 | 6 | 7 | 944,819 |
| 21 books | Writer | Historical | 5 | 11 | 11 | 11 | 6 |
| 21 books | Writer | Flexible | 0 | 0 | 6 | 8 | 2,520,503 |
| 21 books | Writer | Direct | 0 | 0 | 3 | 7 | 5,504,821 |

The two central book ranks for the Z408 profile alone are far apart. Its general median is 501 across the 20 passages. The single Z340 book example ranks second. Adding that one example moves the combined median to 6. The book success rate cannot be extrapolated across keys.

### What changes when the old capacity assumption is removed?

A text in a held-out document can still occur in training. [Exact occurrence checking](results/exhaustive/occurrences.tsv) found 12 of the solved windows and six book strings there. The following are medians of the **paired ratios**, first flexible then direct, each divided by the historical result on the same input. A rank multiplier above one means worse placement. Of the nine general-score firsts and seven writer-score firsts in the historical model, eight and six respectively lose first place under each wider rule.

| Control subset | Number | Candidate multiplier | General rank multiplier | Writer rank multiplier |
|---|---:|---:|---:|---:|
| Solved, in training | 12 | 8.42 / 10.03 | 1.19 / 1.34 | 1.23 / 1.59 |
| Solved, absent | 13 | 8.78 / 10.56 | 2.36 / 2.69 | 1.60 / 1.89 |
| Books, in training | 6 | 102.81 / 175.59 | 6.00 / 14.17 | 45.50 / 93.00 |
| Books, absent | 15 | 98.10 / 166.23 | 1,331.38 / 2,669.31 | 1,347.44 / 2,548.19 |

Five of the seven historical general book successes were present in training. The remaining 15 unseen strings produced two firsts under the old capacities, none under either broader rule. The counts for the writer score are five, zero and zero respectively. The two unseen general firsts are lost on expansion. For the solved controls, every historical first appears in training, and each expansion loses one first under each score.

## Supplying real preceding letters

Two solved windows lack four preceding letters. Each remaining case uses its literal prefix from the same document. Entries are median ranks without and with context. This is more information than ciphertext alone. The fully hidden book tests are the closest in available information to the real target.

| Controls | Score | Historical | Flexible | Direct |
|---|---|---:|---:|---:|
| 23 solved | General | 209 → 5 | 235 → 6 | 255 → 6 |
| 23 solved | Writer | 93 → 4 | 120 → 5 | 199 → 7 |
| 21 books | General | 6 → 2 | 417,118 → 8,632 | 944,819 → 19,617 |
| 21 books | Writer | 6 → 2 | 2,520,503 → 87,852 | 5,504,821 → 191,521 |
| 12 unseen solved | General | 479 → 115 | 2,642.5 → 437 | 3,124.5 → 522.5 |
| 12 unseen solved | Writer | 713 → 45.5 | 2,467 → 98 | 2,710.5 → 110.5 |
| 15 unseen books | General | 194,184 → 41,916 | 268,706,674 → 57,333,032 | 518,336,973 → 125,031,455 |
| 15 unseen books | Writer | 408,032 → 122,191 | 604,883,860 → 209,999,639 | 1,150,860,774 → 424,622,230 |

On unseen solved text, the writer score recovers three of 12 firsts with context under each rule. General English recovers two. Both had zero without context. The writer ranks improve on 11 of 12 under historical constraints and 10 of 12 under either wider rule. On unseen books with context, neither score recovers even one first under flexible or direct rules. The real target has no revealed assignments, and there is no guarantee it continues the preceding words as ordinary prose.

## Applying the scores to Z13

MEIS is the only part of [MY NAME IS](https://commons.wikimedia.org/wiki/File:Zodiac-name.gif) visible to a model with four preceding letters. The historical searches require the old counts and Z13 compatibility with shared cycles. [Capacity](inventory.md) describes the interpretation of these constraints. Neither historical key itself is imposed. The joint rotation models use printed order. Each cell gives the best text and total integer loss, where lower loss ranks first.

| Key rule | Readings | General | Writer | General with MEIS | Writer with MEIS |
|---|---:|---|---|---|---|
| Z408 counts | 1,179,219,690 | HECHURUBUNCHB 123200 | BECOMEMYMACBY 120246 | AACABABUBECAU 122415 | BECOMEMYMACBY 117831 |
| Z340 counts | 76,473,480 | PUMPHTHCHAMPC 147977 | HECOMEMYMYCHY 141225 | PAMPHTHCHAMPC 144790 | PAMPHTHCHAMPC 140966 |
| Flexible cycles | 128,970,316,800 | SMUCHTHEHOUSE 77253 | SOUTHTHEHOUSE 80756 | SOUGHTHEHOUSE 70206 | SOUGHTHEHOUSE 76121 |
| Direct | 208,827,064,576 | HATITUTETOTHE 76088 | SOUTHTHEHOUSE 80756 | SOUGHTHEHOUSE 70206 | SOUGHTHEHOUSE 76121 |

* The [initial](results/exhaustive/target.tsv) and [follow-up](results/exhaustive/loose.tsv) searches retain 1,024 candidates per cell. General and writer lists share 399, 360, 631 and 601 candidates respectively without context, and 368, 347, 601 and 575 with it.
* Pooling all four lists per rule yields 2,505 distinct readings for Z408, 2,469 for Z340, 2,230 for flexible cycles and 2,305 for direct substitution. The first two sets are disjoint from each other and from the others. Flexible and direct share 1,097 readings.
* Across all 8,412 distinct texts, [37 occur in training](results/exhaustive/expanded.tsv). No historical leader list has a hit. The [movable word experiment](units.md) tests the proposals against Z32.
* The [second search](results/exhaustive/verified.tsv) found no better text and one exact winner in each cell. It checked the eligibility, ordering and score of all retained strings. It independently tests optimality at rank 1. The remaining ranks rely on the original search.

## Reproduction and scope

The [transition-cost generator](../src/exhaustive/scores.py) constructs a lower bound for each incomplete context by minimizing the complete integer costs over every possible missing letter. For a partly assigned key, the sum of these minima is still a lower bound. Separate contexts may use incompatible minimizing letters. This makes the bound weaker but cannot exclude a better reading. The [branch search](../src/exhaustive/search.hpp) keeps ties through the cutoff and uses alphabetical order within tied target scores. The [paired implementation](../src/exhaustive/pairs.hpp) shares calculations between the prefix choices and uses AVX-512 when available. Its first 100 general-score rows agree with the earlier control implementation on rank, ties and space size. A separate run containing just the solved windows reproduced all of their rows. The [independent target check](../src/exhaustive/verify.cpp) uses a different sign order and rechecks the optimal cost. Both searches use the same numeric transition tables.

The following commands use the local [training inputs](infill.md) and a release build. The ranking programs emit tab-separated results to standard output. Only the small result tables are tracked.

```sh
build/neural/bin/python -m src.exhaustive.scores build/outputs/infill build/outputs/exhaustive
build/controls build/inputs build/outputs/exhaustive/census.tsv
build/rank build/outputs/exhaustive controls research/results/exhaustive/controls.tsv
build/rank build/outputs/exhaustive paired research/results/exhaustive/controls.tsv build/inputs
build/rank build/outputs/exhaustive target
build/rank build/outputs/exhaustive loose
build/verify build/outputs/exhaustive research/results/exhaustive/target.tsv research/results/exhaustive/loose.tsv
```

Use `build/occurrences build/inputs` on the literal control texts and the target readings, one per line. Include the first four historical lists for the initial table and all 16 lists for the expanded table. The [Lean results](proofs.md) prove structural claims and bounds under explicit assumptions. The C++ ranking outputs and their agreement are computational checks, with no claim of a formal verification of the language rankings.
