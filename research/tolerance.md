# How many readings survive one or two broken turns?

A fixed rotation can fail occasionally. The [solved examples](joint.md) show that it does. I counted the effect of allowing a small number of broken transitions without changing any sign values, adding nulls or moving a single character. The pronounced asymmetry between the short and long messages persists.

| Maximum breaks | Z13 assignments excluded by adding Z32 | Z32 assignments excluded by adding Z13 |
| ---: | ---: | ---: |
| 0 | 0.3264% | 86.9624% |
| 1 | 1.0918% | 67.3460% |
| 2 | 0.3513% | 31.1554% |

These are [exact assignment counts](results/tolerance.tsv) expressed as rounded percentages. Within each row, start with every assignment legal for one message at that budget. Keep it if at least one assignment to the other message fits within the **same total budget**. The budget is shared across letters and messages. Each sign has one fixed value, the messages are in printed order, and each letter may start at a different point of its cycle in June.

One break means that the next occurrence of a letter can use a different sign from the one prescribed. Later steps continue from the sign actually used. A key is counted once at its minimum cost, even if many orders or choices of breaks work. The calculation assumes no language model. For the same test on historical English see [the corpus results](reverse.md).

## Why the short-side percentage rises at first

One exception in June suffices to restore every previously excluded **perfect** Z13 reading. However, the one-break row starts with a larger set. It admits an additional 38,468,102,400 Z13 strings which already require their one exception in April. Of these, 1,832,688,000 need at least another exception to fit June. This explains the small rise in the fraction excluded.

For Z13, try all partitions of its eight sign types. For each group, find the fewest steps that have to be removed for the remaining transitions to fit a single cycle. Add these costs for the groups. Repeat with the projected Z32 sequence as another set of transitions. The signs absent from Z13 can always use four fresh letters, as in [the perfect-case proof](rotations.md). Count a partition with m groups with weight 26 × 25 × … × (27 − m).

## Counting the long side without enumerating 26²⁹ strings

The 29 distinct signs in Z32 would require more than 10⁴¹ assignments by direct search. Eight of the signs either repeat or occur in April. Between these eight types are six runs of June-only singletons. Their lengths are **3, 1, 3, 11, 1 and 2**.

For a given plaintext letter and one of these runs, we only need to know **whether the letter appears anywhere in the run**. In that letter's projected sign sequence, all its signs from the run are consecutive and occur once. They occur nowhere in April. Removing all but one cannot increase the number of breaks. Conversely, expand the remaining sign into a chain in the same order, both in the text and in the cycle. Every internal transition is then correct and the cost of entering and leaving the chain stays the same. This proves equality of the minimum costs.

1. Partition the eight sign types into m groups. Each group represents one plaintext letter. For each group, precompute its minimum cost for every subset of the six runs, replacing each occupied run by a single representative.
2. Combine the groups. Keep the accumulated cost and six counts of how many groups must appear in each run. Discard counts exceeding run lengths, and costs above two. The [implementation](../src/tolerance.hpp) stores these counts as the exponents of a polynomial with integer coefficients.
3. For a run of length L, exactly k designated groups must appear. Any of the 26 − m outside letters is also allowed. Inclusion-exclusion gives the number of ways to fill the run as the sum over j from 0 to k of (−1)^(k−j) × C(k,j) × (26 − m + j)^L. Multiply across the six runs and by the number of ways to label the m groups. An outside letter can receive any sequence of singletons in their printed order without a break.
4. Sum over all partitions. Run this once for Z32 alone and again with the projected Z13 `AEzM[AM` as extra constraints.

## Correcting the last two alphabet sizes

With at least two unused letters, assign one to the circle and one to N and K. Those letters add no cost. That leaves only Z32 assignments using 25 or 26 letters. There are 626,551,380 and 8,336,601 respectively **before** assigning names to the groups. In either case each grouping has 26! labellings.

For m groups among the eight core signs, at most m − 4 of the 21 other signs can join those groups if the final count is to reach 25. Enumerate only these attachments by group and run, with binomial weights for which positions are used. The remaining signs form ordinary set partitions on the other letters, counted with Stirling numbers of the second kind.

At least 17 groups then consist entirely of June-only singletons. K can use such a group untouched by the two other private signs. It has no required April transition and costs nothing. For N and the circle, separately try all four subsets on each occupied group and on the one unused letter when available. Combine disjoint subsets, keeping minimum cost. Retain two outside groups for this step, since at most two can be needed. The [counter](../src/tolerance.cpp) checks that the total number of boundary partitions agrees with the direct Stirling recurrence.

## Cross-checks

- With zero breaks, all three long-side counts agree with the [independent calculation](reverse.md).
- [Exhaustive tests](../tests/tolerance.cpp) compare the run calculation against direct assignment on small alphabets and compare the 25- and 26-letter correction against the individual completion counter on 500 random examples.
- A separate sample of 2,000,000 uniformly generated Z32 mappings agreed within 1.44 binomial standard errors on all six long-side proportions relative to 26²⁹. I used the GCC 13.3 implementation of `std::mt19937_64` with seed 1300321970 and drew letters uniformly in first-occurrence order. The counts for Z32 alone at budgets 0, 1 and 2 were 715,226, 1,757,452 and 1,992,567. The counts also admitting Z13 were 93,252, 573,584 and 1,371,932. This check does not supply the exact totals.
