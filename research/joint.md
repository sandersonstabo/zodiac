# What Z13 and Z32 can tell us about each other

The two ciphers put very different constraints on each other if the writer rotated signs in a fixed order. **Test a proposed Z32 against Z13 first.** The reverse test has little power to eliminate a Z13 reading.

| Assumptions about one shared key | Fraction of legal Z13 assignments excluded by Z32 | Fraction of legal Z32 assignments excluded by Z13 |
| --- | ---: | ---: |
| Each sign always stands for the same letter | 0% | 0% |
| Also require perfect cycling, allow any rearrangement | 0% | 84.4172% |
| Also require perfect cycling, use printed order | 0.3264% | 86.9624% |

A legal assignment satisfies the rules for its own message. The extra test asks whether **any** assignment to the other message can work under the same rules. Each distinct mapping of observed signs to the 26 letters gets equal weight. Neither English frequency nor the likelihood that Zodiac used a particular method enters these percentages. The two cycling tests allow a fresh starting point for each letter in each message.

Allowing [one broken transition across both messages](tolerance.md) reduces the 86.96% figure to 67.35%. Two breaks reduce it to 31.16%. In both cases the converse test excludes at most 1.10% of eligible Z13 assignments.

The [raw texts](../data/sources.md), [short-side proof](inventory.md), [long-side formula](reverse.md), [order-independent proof](reorder.md) and [reproduction notes](methods.md) give the details. Neither cipher is decoded. The evidence here does not establish a common key.

## A test that fits on a piece of paper

In both messages, cross out every sign except N, M and the hook, written `[`. You get `NM[NM` in April and `[M` in June. If those three signs all carried one letter in a fixed rotation, the next sign after the hook would have to be N in April and M in June. Changing the starting point cannot change that successor.

Do the same with the crosshair `z` in place of M. The sequences are `Nz[N` and `[z`. They disagree in the same way. These **two triples account for every Z13 grouping lost** when adding the second cipher in printed order. Only 230 of 255 possible groupings survive. Allowing even one broken turn in June restores all 255. Counting letter strings gives a smaller loss because the two triples can only occur in readings using at most six letters. See [the exhaustive check](rotations.md).

A separate check survives any rearrangement. A and M each occur twice in Z13. Between consecutive uses of a sign, a perfect rotation must visit every other sign for that letter. The plaintext values at Z32 positions 9 and 10 therefore cannot occur on any of the 24 signs absent from Z13. Anyone testing a key can check this before choosing a transposition.

## How often does a convincing match occur by accident?

I used a C++ scanner on 13,111,517,839 ASCII letters in two collections written before the short ciphers. I first required only a shared substitution in printed order. Two different signs could stand for the same letter. I kept every 13- or 32-letter window satisfying the corresponding repeat pattern, then joined pairs on all five shared signs. The fragments could come from different documents.

| Corpus | Distinct Z13 strings | Distinct Z32 strings | Matching pairs | Pairs bounded by word breaks | Also pass the diversity check |
| --- | ---: | ---: | ---: | ---: | ---: |
| [PG-19 books](results/books.tsv) | 2,581 | 2,236,872 | 13,796 | 1,030 | 8 |
| [Congressional speeches](results/speeches.tsv) | 943 | 1,060,018 | 1,827 | 222 | 0 |

The diversity check requires at least five different letters in the shorter fragment and eight in the longer fragment. I added it after finding runs of repeated letters and Roman numerals in the books. Only six distinct matching pairs occur in both collections. The book results use 1,409 different short and 7,764 different long strings. Speeches give 365 and 1,334 respectively.

Here are two accidental matches with clean word boundaries. Each row gives one substitution that works across **all 45 positions**. The two rows use different substitutions.

| Z13 fragment | Z32 fragment | Values of hook, A, M, E and crosshair |
| --- | --- | --- |
| [A FINE VENETIAN](https://www.gutenberg.org/ebooks/10455) | [OF DORSET AND WAS THE DAUGHTER OF ONE OF](https://www.gutenberg.org/ebooks/29107) | T A N F N |
| [AS IN A CANADIAN](https://www.gutenberg.org/ebooks/32707) | [RECEIVED AND INVITED TO VESPERS IN THE](https://www.gutenberg.org/ebooks/40143) | D A N S N |

The sources are unrelated books. Neither pair passes the shared rotation test. These examples show how readily a meaningful phrase can satisfy an exact symbol match.

## A promising rank that missed replication

I fixed the [book comparison](joint-design.md) before counting, then fixed the [speech replication](replication-design.md) after seeing the book result and before processing the speeches. Keep the hook, crosshair and all repeats fixed in Z32. Give A, E and M every possible ordered placement among the 15 upright capital signs used once each. For each placement count how many different pairs fit. The table gives the number of placements scoring at least as high as the real one, including ties.

| Comparison | Books | Speeches |
| --- | ---: | ---: |
| Distinct pairs, primary | 61 / 2,730 (2.23%) | 221 / 2,730 (8.10%) |
| Weight each pair by its occurrence count | 503 / 2,730 | 1,676 / 2,730 |
| Word boundaries on both fragments | 148 / 2,730 | 5 / 2,730 |
| First half of each collection | 156 / 2,730 | 271 / 2,730 |
| Second half of each collection | 31 / 2,730 | 247 / 2,730 |
| Diversity check alone | 111 / 2,730 | 307 / 2,730 |
| Only permute the five shared positions | 14 / 120 | 34 / 120 |
| Only permute the three capital positions | 1 / 6 | 3 / 6 |

The 5% primary criterion passed in books and missed in speeches. The speech word-boundary rank looks strong, but 214 of its 222 matching pairs fall below both diversity thresholds. None reaches both thresholds. Treating the many diagnostic ranks as independent discoveries would be misleading.

An exploratory comparison explains part of the book result. The actual placement preserves both `AM` and `E.z`, where a dot stands for any one character. All seven placements that preserve both directed spacings score well. **The actual placement comes last among the seven in both collections.** These two language constraints alone can help ordinary text score well. The [layout analysis](layout.md) shows why the actual placement becomes unique if we also require the shared signs to fall between two particular columns. That rule was chosen after inspecting the ciphers.

The primary test has little power under one simple model. If every pair and placement that fits is equally likely, a placement gets weight proportional to its pair count. Its likelihood relative to a uniformly chosen placement is its count divided by the mean count. The actual placement gets only 1.216 times the mean in books and 1.189 in speeches. Even the best 136 placements out of 2,730 account for only 6.07% and 6.93% of the matching triples respectively. This illustrates why a high rank alone is weak evidence. The model does not describe the writer's actual choices.

## How strict should the rotation test be?

Of the 13,796 book pairs, 168 use no more signs for any letter than the Z408 key, 299 fit the Z340 limit and 434 fit at least one. The speech figures are 33, 60 and 85. These are upper bounds on usage, with no required order.

| Sample | Pairs | Separate sign sets and cycles | One set, different orders allowed | Same cycle | One broken transition | Two broken transitions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Books](results/books-controls.tsv) | 13,796 | 231 | 0 | 0 | 0 | 12 |
| [Speeches](results/speeches-controls.tsv) | 1,827 | 44 | 0 | 0 | 0 | 1 |
| Z408 extracts with five shared signs | 21,447 | 9,780 | 7,316 | 6,069 | 4,747 | 3,339 |
| Z340 extracts with five shared signs | 17,600 | 3,388 | 2,585 | 1,243 | 2,562 | 3,817 |

All columns keep sign values fixed across a pair. The last two count exact minimum exceptions to one shared cycle. An exception removes one constraint between successive occurrences of a plaintext letter. It does not change the ciphertext. The last two rows use all disjoint 13- and 32-symbol extracts with five shared signs from each solved grid. These correlated examples are a check on the filter. Z340 is measured in printed order using its known sign key before undoing its transposition.

Even these known keys often fail perfect rotation. Zero corpus matches cannot by itself disprove a shared key. The real messages need not be quotations in either collection.

## Checking earlier claims

[The Zodiac Archive, section 6.4](https://thezodiacarchive.com/research/CRYPTANALYSIS.md) already gives the five equalities and reports zero matches between 4,589 name strings and 111 candidate readings. [A separate computational study](https://github.com/winchxyz/zodiac-z13-z32/blob/283893b0f6ebf50c8e84f2fa9a45e3311d04c398/REPORT.md) tested shared-key recovery and individual homophone selection. The [Encyclopedia of observations](https://zodiackillerciphers.com/wiki/index.php?title=Encyclopedia_of_observations) collects earlier work on the symbols and their spacing. I found no earlier statement of the two-triple characterization, the completion formula or these asymmetric counts in the material I checked. That search cannot prove priority.

A [separate name calibration](names.md) shows why the coverage of a candidate list matters. When 111 eligible book fragments are drawn uniformly without replacement, the chance of zero matches against my 3,935 possible name strings is 65.71%. The old list was selected on subject matter. My calculation gives a baseline for a different experiment.

The most useful new evidence would be a reliable piece of plaintext or a better identification of the hooked and circled signs. Splitting the hook alone removes both printed-order triple exclusions. The [sensitivity table](results/circles.tsv) shows how the counts change when the three circled marks are classified differently.
