# How the repeated signs are spaced

**Z13 and Z32 both have a pair spanning all but two units of the message length, and all the repeated classes overlap.** In Z32 the sum of the spans already implies overlap. I found a second effect involving the [five shared positions](shared-positions.md). Both observations constrain possible layouts. Neither tells us the plaintext.

The [research plan](intervals-plan.md) followed Matthew Dominik’s [Z13 recurrence calculation](https://zenodo.org/records/22818582). That publication reports 19,656 out of 5,405,400 arrangements. It explicitly describes a retrospective test. The three pairs can be named in six ways, so the same fraction is **3,276 out of 900,900**, or 1/275. The broad Z32 comparison below adapts the Z13 rule after inspection of both ciphers. An [earlier Z32 study](https://github.com/maddiedreese/zodiac/blob/main/STATUS.md) also counted 13,592,880 placements of the three pairs in a different test.

## The observed intervals

Positions begin at one and continue across the Z32 line break. The span is the difference of the endpoint positions.

| Message | Repeated sign | Positions | Span |
|---|---|---|---:|
| Z13 | A | 1, 12 | 11 |
| Z13 | N | 3, 11 | 8 |
| Z13 | circled mark | 5, 7, 9 | 4 |
| Z13 | M | 8, 13 | 5 |
| Z32 | C | 1, 26 | 25 |
| Z32 | 9 | 2, 32 | 30 |
| Z32 | O | 6, 14 | 8 |

The [transcription theorem](../src/Zodiac/Intervals/Transcription.lean) obtains these positions by looking up the signs in the raw messages. It also checks the sites of the five shared signs and the count of 32 different sign identifiers across both messages. The [sign conventions](../data/sources.md) matter. Treating the three circled marks as distinct, for instance, would change the hypothesis.

## Which conditions matter?

For length n, use an equally spaced triple when present, a **pair** with span at least n−2, mean span of the repeated classes at least (n+1)/2 and a point common to all their intervals. The mean condition needs a total of at least 28 in Z13 and 50 in Z32. The stricter total of 63 uses Z32 itself.

| Conditions retained | Z13 | Z32 |
|---|---:|---:|
| Multiplicities alone | 900,900 | 13,592,880 |
| All four | 3,276 | 119,604 |
| Drop equal spacing of the triple | 32,204 | 119,604 |
| Drop the long pair | 8,868 | 1,380,120 |
| Drop the mean | 5,568 | 164,052 |
| Drop the intersection | 3,512 | 131,349 |
| All four with the observed total as lower bound | 3,276 | 32,565 |
| Also keep the observed order of pair endings | 308 | 2,769 |

In [the full enumeration](results/intervals/conditions.tsv) sum the desired flags. They are 1 for the triple, 2 for the long pair, 4 for the mean, 8 for intersection and 16 for the observed total. Z32 passes the first condition automatically. Order is the rank of each pair's ending cell, starting at zero, when the pairs are sorted by starting cell. This gives 102 for Z13 and 120 for Z32. The triple is separate. The [Z13 proof](../src/Zodiac/Intervals/Short.lean) and [Z32 proof](../src/Zodiac/Intervals/Long.lean) check both full counts and those additional restrictions. The [C++ enumeration](../src/intervals/census.cpp) supplies the deletion table.

### Why the Z32 overlap follows

Write the three starting positions in increasing order as a, b, c and the endings in increasing order as d, e, f. A sign's end lies after its own start. The three intervals need not yet have a common point. Their total span S satisfies

    S = d + e + f − a − b − c
    S + c + 4 ≤ 2n + d.

The two latest endings sum to at most 2n−1 in one-based notation. The two earliest starts sum to at least three. Substitution gives the [bound](../src/Zodiac/Intervals/Width.lean). At length 32, a span sum of at least 63 implies d−c ≥ 3. The interval from c to d belongs to all three pairs. Requiring intersection again discards zero layouts. This implication is particular to the stricter threshold.

### Counting without generating all pairs

Once c < d, any one of the six permutations of d, e, f gives legal pairs. Their sum stays fixed. The [endpoint argument](../src/Zodiac/Intervals/Frames.lean) only needs a, b, e, f to test which permutations can supply the long pair. Given those four positions, let

    δ = max(1, threshold + a + b − e − f)
    k = max(0, e − δ − b − 1).

We need b < c, c+δ ≤ d and d < e. Advancing c by one decreases the number of legal d values by one. The [triangle proof](../src/Zodiac/Intervals/Triangle.lean) gives k(k+1)/2 possibilities. Multiply by the allowed pairings and sum. The [short calculation](../src/Zodiac/Intervals/Steps.lean) additionally chooses a positive step and a start for the triple, excludes occupied cells and verifies that the triple reaches the common interval.

## Can these layouts carry ordinary words?

Use the [previous word sources](reversal.md#reproduction) with two or more complete words per 13 letters in forward order. A layout fits if every repeated sign can receive a consistent uppercase letter. Different signs may take the same letter. One change permits replacing at most one plaintext letter. The [counter](../src/intervals/words.cpp) checks its two scores against the earlier 1,024 orders for each source. These are occurrences, so repetitions of a phrase matter.

| Population of layouts | Number of layouts | More exact book matches than Z13 | More matches within one change |
|---|---:|---:|---:|
| All | 900,900 | 74,811 | 162,306 |
| All four criteria | 3,276 | 502 | 1,109 |
| Also pair order 102 | 308 | 28 | 92 |

Of 18,893,491 occurrences in the first PG-19 shard, 75 fit the printed pattern exactly and 1,854 fit within one change. Every one of the 3,276 layouts has an exact hit somewhere. With the same criteria in Brown, the printed pattern fits one and 19 respectively. The 58 solved examples supply zero for both. The much smaller solved set has little power to differentiate layouts. The [word table](results/intervals/words.tsv) also includes early and later letters and the historical text sample. Its bit 16 selects the printed pair order.

The short message's relative position changes when spelling tolerance changes. An attractive phrase in a large sample shows feasibility. It cannot establish an intended phrase without a successful independent prediction.

## Ordered controls

The [sampling plan](intervals-controls-plan.md) asks how much of the spacing is a normal consequence of a real writer's sign usage. The solved data are the first 390 cells of Z408, the 340 printed cells of Z340 and a reordering of the same 340 cells along its solution route.

No consecutive window of 13 cells has just eight distinct signs in any view. In the three views there are respectively 39, 27 and 9 windows of 32 cells with 29 distinct signs. Of these, 29, 23 and 8 have exactly three pairs. None has a pair spanning 30 or more cells. The windows overlap, and two views use the same message.

For a second comparison I sampled disjoint subsets of 13 and 32 positions conditional on the complete joint multiplicity profile. Within each subset I restored the archived order. In the mixed runs the subsets can interleave. In the halves runs the 13 cells must come from the first half and the 32 from the second. Neither scheme produces continuous English. They compare spacing.

| View and source | Both pass the broad spacing rule | Both pass with Z32 total ≥ 63 | Both pass the broad rule with both orders fixed |
|---|---:|---:|---:|
| Independent shuffling | 269 | 71 | 0 |
| Z408 mixed | 327 | 92 | 1 |
| Z340 mixed | 457 | 131 | 3 |
| Z340 solution order, same mixed draws | 371 | 102 | 1 |
| Z408 halves | 597 | 162 | 5 |
| Z340 halves | 274 | 86 | 1 |
| Z340 solution order, halves | 284 | 62 | 3 |

Each row uses 8,388,608 trials. The broad paired rates range from 32 to 71 per million. Conditional simulation error at these rates is about 2 to 3 per million for one standard error. For the independent shuffle the exact expected counts in the first two columns are 268.4 and 73.1. Across all marginal tests the maximum absolute discrepancy was 2.20 binomial standard errors. Counts in the final column are too small for close comparisons. Some archival orders make the broad signature appreciably more common than shuffling. The comparison cannot establish intent.

### Sampling details

The [sampler](../src/intervals/subsets.hpp) assigns each archive sign one role or leaves it unused. Within the two subsets the required roles (short copies, long copies) have counts (1,0) once, (2,0) once, (3,0) once, (0,1) 21 times, (0,2) three times, (1,1) three times and (2,1) twice. When f occurrences of a sign are available, the mixed role (a,b) has C(f,a)C(f−a,b) possible position choices. In halves the counts are C(left,a)C(right,b). A dynamic program with exact integers sums the product of remaining choices for every role. Sampling proportional to each continuation count and then uniformly selecting that sign's occurrences gives equal mass to each pair of allowed position subsets. If a 64-bit draw straddles a probability boundary, the program reads more bits. The [tests](../tests/intervals/controls.cpp) enumerate small cases independently and compare ordered samples against reconstructed texts.

In [controls.tsv](results/intervals/controls.tsv) the short and long fields use the same flags as the layout table. The field named both uses 1 for short success, 2 for broad long success, 4 for strict long success, 8 for at least 38 free unit placements, 16 for minimum overlap of at least two shared cells, 32 and 64 for the printed short and long pair orders and 128 for at least one shared cell. A sum of flags requests all corresponding conditions.

## Reproduction

Follow the [build instructions](methods.md) and [prepare the earlier word tables](reversal.md#reproduction). From the project root run

```sh
cmake --build build --target intervals interval_words interval_controls test_interval_phrases test_interval_controls --parallel 4
out=research/results/intervals
build/intervals > "$out/conditions.tsv"
OMP_NUM_THREADS=4 build/interval_words build/inputs solved early later historical brown books > "$out/words.tsv"
OMP_NUM_THREADS=8 build/interval_controls > "$out/controls.tsv"
ctest --test-dir build -R '^interval_' --output-on-failure
lake build Zodiac.Intervals.Long Zodiac.Intervals.Short Zodiac.Intervals.Transcription
```
