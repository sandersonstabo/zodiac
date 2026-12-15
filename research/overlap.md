# Do the same signs stay together when the key changes?

There are four pairs of signs that stand for the same letter as one another in both solved messages. A pair can stay together even if its letter changes. For example, T and X both stand for O in Z408 and both stand for R in Z340. The comparison uses the [standard ASCII transcription and working keys](../data/sources.md). Letters in the first column denote the handwritten signs.

| Pair | Z408 | Z340 | Positions in Z32, one-based |
|---|---|---|---|
| # and % | L | T | 5 and 24 |
| P and k | I | I | 30 and 7 |
| T and X | O | R | 16 and 18 |
| E and Z | E | R | 27 and absent |

The first three pairs are intact in Z32. All six signs occur just once each, and none occurs in Z13. Z13 does use E. The P and k equality is also contained in the [five old letter agreements](shared-traits.md), so those facts cannot be counted as independent evidence.

## How unusual are four pairs?

Among 47 signs present in both solved keys, Z408 makes 56 equal pairs and Z340 makes 46. If we randomly permute one set of labels, holding both group sizes fixed, we expect 56 × 46 / 1,081 = 2.38 joint pairs. The exact chance of four or more is **20.30%**. This comparison gives little reason to assume the whole partition persisted.

The [counter](../src/overlap.hpp) places one old letter group at a time into the other key's groups. Putting u members into a column with c open places contributes u(u−1)/2 pairs and C(c,u) choices of slots. Multiply by the row factorial for the distinct signs, sort the unused column sizes, and memoize by row and remaining capacities. The denominator is 47!. To compute the upper tail, only counts up to four are needed. Brute-force permutations through eight members verify the recursion.

## The three intact pairs in Z32

Conditional on these four disjoint pairs, select a subset of the 47 common signs. The table gives the exact probability of including at least as many complete pairs. The last column samples separately within strata according to whether the ASCII identifier is an ordinary capital and how often the sign occurs in the two old ciphertexts combined. Frequency bins are under 10, 10–14, 15–19 and at least 20.

| Selection of common signs | Size | Complete pairs | Uniform | Stratified |
|---|---:|---:|---:|---:|
| Z13 | 6 | 0 | 100% | 100% |
| Z32 | 25 | 3 | 5.57% | 7.03% |
| Either short cipher | 27 | 3 | 8.91% | 16.91% |
| In Z32 and absent from Z13 | 21 | 3 | 1.83% | 1.77% |
| Same restriction and used once in Z32 | 19 | 3 | 0.94% | 1.19% |

The last rows are narrower questions chosen **after seeing where the signs fall**. The 0.94% figure cannot be used as a discovery probability. The bins are exploratory too. Both calculations assume exchangeability within classes. For uniform sampling, choose which pairs appear twice, which once, which member of each single pair to use, then fill the remaining slots from 39 isolated signs. For strata, count the subsets containing each collection of complete pairs and use inclusion-exclusion. Both are checked by enumerating small examples.

## A prediction that can fail

If the writer preserved all three equalities, a printed-order Z32 guess must agree across all three pairs of positions in the table. The four distinct direct texts from the [published comparison](historical-screen.md) match 0, 1, 0 and 1 of them in source order. No text matches two. A stronger assumption that the stable P and k still mean I conflicts with any direct reading ending in INCHES, which puts H under P. The shared letter alone could change while keeping the pair.

Reproduce the [exact counts](results/overlap.tsv) with `build/overlap` from the repository root. Changing the transcription or either old key can change which signs qualify.
