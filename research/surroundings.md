# Testing the rest of Z32

**The long text offers little independent support for I AM NOT ONLY MAN under the four-skip model.** The proposed short key leads to six [precise predictions](free.md). Here we test all the remaining characters without prescribing any number words or singling out an appealing long reading. A separate [number-word check](numbers.md) makes stronger assumptions.

## What is being scored

For each placement in the [plan](surroundings-plan.md), condition on the two units as whole words in printed order and on the lengths of the three gaps around them. Remove the 13 letters of those two units. There are 19 letters left. A set M of possible 19-letter strings represents a family of compatible keys. The score adds the probability of **every string in M**, including all word splits inside each gap. Zero-length gaps have weight one. The conditioning omits the probability of the unit words and the gap lengths themselves.

The book source uses 1,231 PG-19 training documents and adds one count of each individual letter. The writer mixture takes a quarter of the token probability from the seven earlier letters. After [exclusions](../src/surroundings/distribution.hpp) the totals are 82,093,934 and 1,899 tokens. The primary model uses equal probability of no substitution and one substitution outside the units, with each of 19 positions and each of the 25 different letters equally likely. This is a sensitivity test. The observed letters can differ due to mistakes in the writing, encryption or modern reading.

Each letter constraint is a set of permissible capitals. [The search](../src/surroundings/boxes.hpp) partitions feasible keys into disjoint products of these sets by fixing repeated signs and resolving any remaining rotation conflicts. It accepts an entire product only if every assignment in it fits. For the six actual placements its counts agree with [Lean](../src/Zodiac/Free/Count.lean). Under the ordinary key, each placement here has 26¹³ continuations. At four skips, starts 15–19 retain 4.85% each and start 20 retains 5.93%.

For a training word matching every set, the number of allowed changes is the sum over positions of the set size minus one. A single incompatible position contributes the size of that set. Two incompatible positions contribute zero. [Lean proves](../src/Zodiac/Substitution/Count.lean) this equals trying all substitutions and verifies the product rule across word boundaries and the normalization over 950 equiprobable cases. The [implementation](../src/surroundings/tokens.hpp) sums counts by bitsets and uses floating point for probabilities. The proofs cover the counting identities. The word probabilities, corpus preparation and program are empirical calculations with [separate tests](../tests/surroundings).

## Results

Divide the total probability by |M| / 26¹⁹ to compare with uniform letters. The [six rows](results/surroundings/contrasts.tsv) below use the writer mixture with a possible edit. Kept mass compares the language weight of the four-skip set to the same placement without the skip limit. The final two columns count feasible rearrangements with at least the observed absolute probability mass.

| RADIANS starts | Mass | Ratio to uniform | Kept mass | Shared singletons | Outside both units |
|---:|---:|---:|---:|---:|---:|
| 15 | 4.50 × 10⁻¹¹ | 0.286 | 0.269% | 597 / 2,184 | 256 / 1,024 |
| 16 | 2.55 × 10⁻¹¹ | 0.162 | 0.140% | 651 / 2,028 | 226 / 1,002 |
| 17 | 5.75 × 10⁻¹² | 0.037 | 0.047% | 823 / 1,872 | 304 / 966 |
| 18 | 9.29 × 10⁻¹¹ | 0.591 | 0.466% | 224 / 1,716 | 106 / 919 |
| 19 | 7.15 × 10⁻¹¹ | 0.455 | 0.349% | 318 / 1,560 | 121 / 881 |
| 20 | 7.78 × 10⁻¹¹ | 0.405 | 0.322% | 323 / 1,820 | 113 / 543 |

The shared-singleton test exhausts placements of E, the hook and the crosshair, holding pairs and units fixed. It includes the actual assignment. The outside control uses 1,024 independent shuffles of all signs outside both units per start. The table conditions on the surviving arrangements. For all trials use 2,184 singleton placements per start except 2,730 at 20, and 1,024 in each outside control. Failed arrangements have zero mass. The [comparison table](results/surroundings/contrasts.tsv) also ranks the normalized ratio.

**The result is sensitive to limiting rotations.** Summing over the six placements, then dividing by the summed uniform mass, gives 0.326 with the four-skip limit and 5.75 without it on the same placements. With the limit only 0.285% of the ordinary language weight remains. There may be other placements if we abandon the skip limit. This comparison does not add those.

The [short-text table](results/surroundings/fills.tsv) sums over all placements attainable within four skips for each of the two short families. There are 48 feasible fills for A?MNOTONO?MAN, 554 for I?MNOTONO?MIN. With equal prior weight per placement, 37 of the former and 102 of the latter exceed the reference long-text mass. With each fill divided by its number of feasible placements the counts are 37 and 107. By summed mass relative to summed uniform mass they are 26 and 78. Those rivals need not be good Z13 readings. This is a test of what Z32 alone contributes. Raw [key counts](results/surroundings/layouts.tsv) and [scores](results/surroundings/language.tsv) use the same layout identifiers.

## What the ratio can tell us

For the [planted controls](planted-layouts-plan.md), permute the 26 letters independently at each of the 19 positions. This preserves the number of allowed strings and their pattern of coordinate differences. It can change equality between letters at different sites. The [other controls](relabel.md) keep the cipher structure more intact.

Suppose a finite list of bijections sends every possible string to every target equally often. For any fixed set of distinct strings and any nonnegative integer language weights, [Lean proves](../src/Zodiac/Planting/Calibration.lean) that the normalized ratio averages one over those bijections. The fraction at or above a positive integer k is at most 1/k. The identities apply to rational tables after rescaling. The bound is for a specified test and a balanced population. It does not automatically apply to a selected winner, the small sample of rearrangements, or a different prior on keys.

To [plant a real passage](../src/surroundings/plant.hpp), draw a uniform string in the allowed set and condition the random permutation on sending it to the passage. Each compatible permutation has exactly one such source. In the ideal balanced experiment a particular output's relative weight is proportional to its language mass. Real solved passages can differ from the assumed word distribution. The controls check the magnitude of that difference.

| Passage source and model | Trials | Planted beats paired shuffle | Planted ratio ≥ 1 | Planted ≥ actual | Shuffle ≥ actual | Loss per letter |
|---|---:|---:|---:|---:|---:|---:|
| Solved, books literal | 4,008 | 3,516 | 2,232 | 2,870 | 668 | 3.123 |
| Solved, books edited | 4,008 | 3,487 | 2,391 | 2,985 | 764 | 2.948 |
| Solved, writer literal | 4,008 | 3,507 | 2,319 | 3,026 | 774 | 3.124 |
| Solved, writer edited | 4,008 | 3,498 | 2,464 | 3,137 | 884 | 2.940 |
| Held-out books, writer edited | 4,992 | 4,885 | 4,750 | 4,921 | 1,090 | 1.564 |

Each of 668 overlapping solved windows supplies six trials by removing the same cells as the units. The retained letters can cross word boundaries. The 13 held-out books supply three runs cut at whole word boundaries for each of 64 samples per placement and book. The [run counts](results/surroundings/distinct.tsv) show any repeated runs. Loss is the mean negative natural log of the probability of the retained letters divided by 19. See [calibration](results/surroundings/calibration.tsv) and [individual observations](results/surroundings/planted.tsv).

The primary model preferred the planted solved layout to its paired control 87.3% of the time, but 38.5% of its planted scores still fell below one. A low score is a reason for caution, never a logical exclusion. The controls also show why book-only tests can overstate the quality of a recovery on this material.

## Reproduction

Use the prepared input and writer files from [the short test](fills.md).

```sh
out=research/results/surroundings
OMP_NUM_THREADS=8 build/surrounding_census 1024 > "$out/layouts.tsv"
OMP_NUM_THREADS=8 build/surrounding_language build/inputs build/fills/writer.txt all 0 40000 > "$out/language.tsv"
OPENBLAS_NUM_THREADS=1 build/neural/bin/python -m src.surroundings.trials build/inputs > build/fills/excerpts.tsv
OMP_NUM_THREADS=4 build/surrounding_calibrate build/inputs build/fills/writer.txt < build/fills/excerpts.tsv > "$out/planted.tsv"
python3 -m src.surroundings.compare "$out" build/fills/excerpts.tsv
```
