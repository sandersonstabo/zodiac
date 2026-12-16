# Two projections of the Z340 route

The original increment gives an interesting group of shared signs but **no exact pair** in the historical or grammar searches. A different increment gives four full matches with one submitted short string. That alternative was selected by search. Its four matches have the same five-letter signature and require at least 15 skipped signs. They supply no identity evidence.

The [plan](diagonal-plan.md) follows the first nine rows of [Oranchak, Blake and Van Eycke](https://arxiv.org/pdf/2403.17350#page=26). From the top left move down one, right two and wrap the coordinates separately. The [Lean route proof](../src/Zodiac/Diagonal/Geometry.lean) checks all 153 cells against [the solved reading order](../data/solutions/z340-route.tsv). The [June manuscript](https://www.zodiackiller.com/PLHR.html) supports lining up the left ends. This extends an earlier [historical screen](historical-screen.md) that already included the native route.

* **Native grid.** Use one row of 13 for Z13. Use two rows of 17 for Z32 and skip the final two empty cells. Z13 becomes `AN000NMEzKM[A` in the [sign convention](../data/sources.md). The three consecutive identical signs must give identical plaintext letters. Cells 4 and 5 then cannot start NOT. The three reference short texts each need five changes, the maximum possible for Z13. No literal entry in the comparison pool fits within one change.
* **Nine-row projection.** Follow the original route and ignore cells beyond each message. Nine moves advance 18 columns, or one place on a row of 17. This leaves the short message in printed order. The two occupied rows of Z32 interleave, offset by two columns. The six signs at cells 15–20 become `[EALMz`. They include all five signs shared with Z13, with L between A and M. No other nonzero increment among 16 on this grid gives a span below 12.

## How surprising is the cluster?

[The cluster comparison](diagonal-cluster-plan.md) was set up after seeing the run. A span includes both ends. The denominator includes the observed arrangement. The second column fixes the route. Later columns select the best span over the specified alternatives. No starting positions were searched in these counts.

| Five-site set | Fixed span at most six | Any nine-row increment | Any native or nine-row increment |
|---|---:|---:|---:|
| Any singleton signs | 48 of 65,780 | 772 of 65,780 | 1192 of 65,780 |
| Hook, crosshair and three capital singletons | 4 of 455 | 8 of 455 | 19 of 455 |
| Also place two capitals above and one below | 2 of 135 | 2 of 135 | 7 of 135 |
| Also keep each printed group in three adjacent columns | 2 of 4 | 2 of 4 | 2 of 4 |

[Lean proves the fixed count of 48](../src/Zodiac/Diagonal/Singles.lean) by covering every admissible site set with a window. [The panel proof](../src/Zodiac/Diagonal/Panel.lean) checks the 455, 4, 8 and 19 counts and both fixed-route conditional rows. Each of the four compact cases fits a span of six if any interleaving offset is allowed. The grouping already visible in the printed rows explains much of this result. [The full span histograms](results/diagonal/cluster.tsv) include circular windows, ordinary interleavings and [the actual positions under each order](results/diagonal/orders.tsv).

Among disjoint 13- and 32-letter windows of the solved messages with exactly five shared signs, each occurring only once in the longer window, the fixed route gives such a run 18 times in 8,281 Z408 pairs and zero times in 3,080 Z340 pairs. The draws overlap heavily. The reference layout has a much larger fraction of singletons than most solved excerpts. These are descriptive comparisons.

## Letter test

The short pool comprises 4,831 distinct length-13 strings including generated name forms. The long pools comprise four historical strings and 15,653 full 32-letter phrases in each unit order from the [earlier grammar](clues.md). The cost of a pair is the minimum number of letter changes to satisfy all repeated and shared signs. Every sign keeps a most frequent letter. The [full table](results/diagonal/pairs.tsv) separates the single-message costs from the joint costs.

| Minimum joint changes | Four long proposals | RADIANS first | INCHES first |
|---|---:|---:|---:|
| Printed | 1 | 2 | 2 |
| Native | 6 | 5 | 5 |
| Nine-row projection | 4 | 1 | 2 |

Many short strings were selected precisely for printed repetitions. When literally paired with their true solved letters, all 41,673 [control pairs](results/diagonal/solved.tsv) fit in known reading order. Applying an extra native or alternative route gave no match within two, and the nine-row projection gave two. These controls test whether a wrong order destroys a known text. They cannot tell us how often searching many texts will produce another one.

### Four hits on a different route

The search covers 245 distinct route pairs, including 192 native combinations, the printed baseline, one-sided variants and the nine-row alternatives. Only one condition gives an exact historical-short and generated-long pair. Leave Z13 in printed order, move down one row and left three columns on the native Z32 grid, and use the first unit order. One submitted string matches four phrases, all with the same assignment SHRNN in sign order A E M hook crosshair. The [skip and break scores](results/diagonal/hits.tsv) use the post-transposition order in each text. They require 15 or 17 skipped signs and at least five broken transitions on four letters.

The [follow-up control](diagonal-repeat-plan.md) gives each reassignment the full search. A success is at least four exact pairs under a single combination of route and long pool.

| Short pool | Reassignment | Fixed selected condition | Best condition | Best from one shared signature |
|---|---|---:|---:|---:|
| Combined | Move A E M among 15 capitals | 9 of 2,730 | 137 of 2,730 | 134 of 2,730 |
| Combined | Permute the five sites | 2 of 120 | 11 of 120 | 9 of 120 |
| Submissions alone | Move A E M among 15 capitals | 6 of 2,730 | 27 of 2,730 | 27 of 2,730 |
| Generated alone | Move A E M among 15 capitals | 3 of 2,730 | 106 of 2,730 | 103 of 2,730 |

The submitted-only result is a follow-up chosen because the observed string came from that source. The four hits are variations of one fit. [All control scores](results/diagonal/labels.tsv) include the six permutations of only the three original capitals. The route choice does not follow the historical increment. Treat the fit as an example of the ambiguity of lookup against a large pool.

## Reproduction

Use the inputs prepared for the [historical screen](historical-screen.md). The [C++ census](../src/diagonal/census.cpp) checks the solved route before calculating any results. [The tests](../tests/diagonal/census.cpp) compare cyclic spans, exact minimizers and frequencies with direct enumeration. An independent Python calculation agreed with all six output counts for each of 2,856 label controls in the combined pool.

```sh
OMP_NUM_THREADS=5 build/diagonal_census build/inputs research/results/diagonal
```
