# Why the shared signs rank highly

The [main language comparison](linkage-plan.md) places the actual links **41st of 2,730**. Most of that advantage can be reproduced using just two pairs of signs whose [spacings](layout.md) agree across the ciphers. Neither the rank nor the alignment identifies a plaintext.

## Results for every letter assignment

Each score sums the weights of all assignments, including unfamiliar names, misspellings and gibberish. The program eliminates private signs before combining the two tables of 11,881,376 shared assignments. Each number below uses direct sums with floating-point arithmetic. The span includes the current letter. The primary comparison uses Brown with two preceding letters. Both general corpora are mixed with the seven early letters at a 75 to 25 ratio.

| General corpus | Span | Actual score | Placement rank of 2,730 | Best placement | Best score | Same five sites, rank of 120 |
|---|---:|---:|---:|---|---:|---:|
| Brown | 3 | 2.10159 | 41 | PLW | 13.1368 | 5 |
| Brown | 2 | 34.5480 | 79 | LEP | 573.276 | 7 |
| Books | 3 | 20,768.21 | 103 | PWL | 582,931 | 25 |
| Books | 2 | 4.37201 | 52 | PWL | 49.9104 | 7 |

For each rank count all scores at least as high as the actual one, including the actual one. A placement such as PLW assigns the Z13 signs A, E and M to the sites labeled P, L and W respectively in Z32. The hook and crosshair stay in place for the first ranking. The last column instead permutes all five labels among the original five sites. These are different comparisons. Neither corresponds to drawing the two messages at random from the writer.

A defect in the model is large enough to be decisive. When all five shared signs mean X, the best Z13 completion in the primary model is 13 consecutive Xs. That one five-letter assignment supplies **98.2%** of the books score at span 3 and 4.8% of the Brown score. Five Zs supply 77.7% of the Brown score at span 2. The scoring rule discounts common letter frequencies every time a sign repeats. Some repeated rare letters have a large conditional probability relative to their tiny initial probability. This can overwhelm ordinary language.

| General corpus | Span | Rank excluding one-letter assignments | Rank keeping ≥4 distinct letters | Rank keeping 5 distinct letters |
|---|---:|---:|---:|---:|
| Brown | 3 | 14 | 14 | 11 |
| Brown | 2 | 138 | 74 | 91 |
| Books | 3 | 161 | 120 | 5 |
| Books | 2 | 65 | 81 | 91 |

These are diagnostics chosen after seeing the defect. The [exact tables](results/linkage/) partition each score by the number of distinct letters among the five values. The columns d1 through d5 sum to the full score. The normalization of Z32 across placements agrees within 8 parts in 10¹⁴ in each run.

## How much follows from shared spacing?

The [follow-up](contributions-plan.md) compares all 32 subsets, including the empty one. Individual links have scores from 0.99899 to 1.00080 under the main model. Two pairs stand out.

| Links retained | Shared property | Score |
|---|---|---:|
| A, M | Adjacent in this order | 1.81383 |
| E, crosshair | One intervening sign | 1.21323 |
| Hook, crosshair | The two special shapes | 1.00010 |
| All except hook | Both short spacings | 2.18256 |
| All five | Printed placement | 2.10159 |

The product of the first two values is about 2.20, already close to the score retaining both pairs. Requiring A and M to stay adjacent in that order changes the rank to **11 of 104**. Keeping hook, A and M together leaves only E to move and the observed E ranks first of 13. The latter rank drops to fifth with books at span 3.

Of the [six placements](alignment.md) that align four signs, only ELH beats AEM on the full Brown span-3 score. ELH ranks 19th overall in that comparison. Its first two links map the adjacent A and E at the beginning of Z13 to adjacent E and L in Z32. Those two alone score 1.9074. Five Xs account for 48.5% of ELH's full score of 3.05265. Excluding assignments with fewer than four different values reverses the order of ELH and the observed placement.

There is a mathematical reason for caution. For normalized projections f and g and positive normalized reference p, the [Lean identity](../src/Zodiac/Linkage/Structure.lean) states

    score − 1 = sum of (f − p)(g − p) / p.

If the two projections coincide, the excess is a sum of squares divided by positive numbers. It is positive unless both equal p. For example, two ordinary adjacent pairs with the same non-independent distribution can earn a favorable score entirely because of that distribution. Lean proves this identity for finite rational weights. It does not certify a floating-point score, independence of the ciphers or an authorial intention.

## Known-answer controls

At span 2 the observed rank is 79. The [154 control rows](results/linkage/calibration-brown-2.tsv) give 4 of 77 joint encodings and 5 of 77 independent encodings at rank 79 or better. No row in either group reaches the top 10. The approximate mean ranks from the fixed pilot are 1,292 and 1,416 respectively. This version shows little ability to distinguish the planted keys near the observed threshold. The examples share source passages.

Where the search stopped upon finding 79 rivals, rank_low is a lower bound. For a rank of 79 or better the program examines every triple. The least relative separation from a rival was greater than 0.000014. The [calibration plan](calibration-plan.md) explains the primary threshold at span 3.

For span 3, all [154 new control rows](results/linkage/calibration-brown-3.tsv) finished all 455 sets of six orders. This exceeds the planned minimum. The smallest reported relative gap to a rival was 6.19 × 10⁻⁸. The largest discrepancy in the normalization was about 10⁻¹³. The column named rank_low now gives the full inclusive rank in every row. The actual ciphers' rank of 41 is the descriptive cutoff chosen before looking at the controls.

| Primary Brown span 3 statistic | Shared key | Independent keys |
|---|---:|---:|
| Top 10 | 1/77 | 2/77 |
| At least as high as the printed links | 4/77 | 3/77 |
| Top tenth | 18/77 | 6/77 |
| Mean rank, fixed pilot estimate | 1,008.7 | 1,439.5 |
| Mean rank, complete search | 1,000.7 | 1,438.8 |
| Median rank, complete search | 944 | 1,472 |
| First of the six orders of the original set | 22/77 | 9/77 |

The linked rank beats its paired independent rank 47 times out of 77. The method detects some genuine sharing over the full distribution. Near the actual rank, both groups have very few examples and differ by one. The observed rank alone offers little evidence for treating the short and long keys as identical. These are descriptive comparisons. The overlapping windows, selection of the observed threshold and artificial encodings preclude reading these fractions as a probability of sharing.

Under the additional requirement of at least four different letters, the printed links have rank 14. Five linked and one independent examples reach it. Four of the five linked examples are the same four passages that meet the primary threshold. Full mean ranks are 1,016.3 and 1,390.6. This restriction was proposed after seeing how a repeated X distorted the score, so the small tail count needs independent confirmation.

The [longer-context sampling test](sampling.md) did not produce reliable rankings. Both samplers missed the known rank even at span 3.

## Reproduce the direct calculations

With the [inputs and build](methods.md) in place, use these commands. Replace brown with books and 3 with 2 for the other direct sums.

```sh
build/linkage build/inputs brown 3
build/relocate build/inputs brown 3
build/subsets build/inputs brown 3 AEM ELH HEM MLF MLH ELF
build/calibration build/inputs brown 2 1 77 79
build/calibration build/inputs brown 3 1 77 2730
```

The [saved calculations](results/linkage/) include all 120 permutations and five omissions in each link table, all 2,730 placements in each relocate table and all 32 subsets for each of the six aligned placements in each subsets table. The subset bits column subtracts contributions assigned to smaller subsets from the base-two log of the current ratio. Each share row splits those contributions equally across participating signs. The peak rows give an assignment in hook, crosshair, A, E, M order, its contribution to the full ratio, the most heavily weighted short completion given that assignment and its conditional fraction. A peak is one summand, not a proposed solution.
