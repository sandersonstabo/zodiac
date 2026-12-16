# How much does a one-letter repair buy?

One flexible letter in the two Z32 unit words changes the surviving weight of the whole writer model on Z13 from **0.1480% to 12.46%**. Two bring it to **25.25%**. This effect is much larger than adjusting the short text's spelling rule alone.

The [plan](short-tolerance-plan.md) separates two changes. One is a probabilistic spelling channel in Z13. Independently, let up to a fixed number of the thirteen letters of RADIANS and INCHES in Z32 differ from what is requested. Keep every sign consistent in both texts and each letter's signs in the same cyclic order, allowing independent phases. A reading that permits 50 different repairs counts once, at its lowest cost. The test assigns no likelihood to a particular spelling error, includes no insertion or deletion and does not evaluate the other 19 letters of Z32.

## Why the exact words cost so much

Consider all short texts with a shared rotation, before requiring the two words. The triple circle must have a value outside the nine distinct letters of those words to let both fit exactly. A, N or M can take a unit letter in some placements. The following rows each test a single restriction and then all four together.

| Z13 sign required to avoid RADINSCHE | Equal weights | Writer, whole, optional short change |
|---|---:|---:|
| A | 65.38% | 37.02% |
| N | 65.38% | 53.21% |
| Circle | 65.38% | 19.70% |
| M | 65.38% | 27.35% |
| All four | 16.74% | 0.1163% |

The model assigns 32.41% of the circle's weight to E, 16.74% to A and 15.03% to H. Each of those letters must occur in the two requested words. The circle restriction alone leaves plausible letters, most notably T. The [nineteen-row description](covering.md) explains how the restrictions combine.

Of the surviving exact weight, 78.59% lies in the all-four row and 20.84% in the disjoint placement (10,17). The remaining seventeen rows contribute 0.58% after removing duplicates. By count those shares are 93.77%, 5.84% and 0.39% respectively. Figures are rounded separately.

## How fast the word weight returns

All columns give percentages of their own populations before the two units. The rightmost column reports the strongest individual word path at **exactly** that cost. These paths can include nonsensical grammar and answer fragments. They are computational diagnostics.

| Z32 changes allowed | Equal weights | Books | Contemporary | Writer | Writer path, as emitted |
|---:|---:|---:|---:|---:|---|
| 0 | 17.85 | 0.1288 | 0.1289 | 0.1480 | UPONLILTLEOUT |
| 1 | 42.10 | 10.73 | 12.15 | 12.46 | ONTHEDEFEATOF |
| 2 | 70.11 | 21.66 | 23.66 | 25.25 | SHESTATETHESE |
| 3 | 88.69 | 54.30 | 56.05 | 57.34 | SOUTHTHEHOUSE |
| 4 | 97.11 | 69.51 | 70.46 | 75.73 | ICONSISTSTOIT |
| 5 | 99.59 | 94.05 | 94.22 | 95.38 | OFIMAGANATION |
| 6 | 99.97 | 98.90 | 98.81 | 98.91 | INDIAWASANDIS |
| 7 | 99.99994 | 99.9998 | 99.9998 | 99.9998 | ITHEAWASATHIS |
| 8 | 100 | 100 | 100 | 100 | AONDIVISIDNAS |

All three language columns use whole words with an optional short substitution. At one and two long substitutions, respectively, the literal writer model gives 12.48% and 25.76%, and the clipped writer model with spelling tolerance gives 9.88% and 24.07%. Compare the [full marginal optima](short-words.md) for the strict question. The cost-specific paths in this table have not been optimized over sums of divisions.

ON THE DEFEAT OF assigns E to the circle. A fixed, shared, error-free cycle then excludes E everywhere in Z32. The E in INCHES must change. The string is only 3.59% of the writer weight at cost one. It lacks any clear connection to the sentence that introduces Z13.

## Verification

The [converter](../src/short/thresholds.hpp) turns legal sets of sign groups into independent letter choices, subdividing a set whenever a forbidden combination remains. It groups the repeated values by membership in the nine unit letters, intersects with the short cycle constraints and removes lower-cost cases before counting again. The [C++ program](../src/short/profile.cpp) uses the same exact word sums as the main search. The [comparison test](../tests/short/thresholds.cpp) independently minimizes the letter discrepancies over all 420 placements for fifteen sample points at each of nine minimum costs.

The [unweighted counts](results/short/profile.tsv) agree at every threshold with the [earlier enumeration](results/units/tolerance.tsv). For all twelve word settings the cost-zero weight agrees with the exact union. The sums over minimum cost, over circle value and over the 16 possible subsets of repeated signs each recover exactly the common-rotation total. The full results are available for [books](results/short/book-profile.tsv), [contemporary](results/short/contemporary-profile.tsv) and [writer](results/short/writer-profile.tsv). The fields called sets count internal disjoint pieces used for summation. Different partitions of the same family can have different numbers of pieces.

```sh
build/short_profile
build/short_profile build/inputs
build/short_profile build/inputs build/outputs/spacing/terms.tsv
build/short_profile build/inputs build/outputs/spacing/terms.tsv writer
```
