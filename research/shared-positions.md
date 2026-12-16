# What do the five shared signs rule out?

**For the printed pairs of Z32, 25 of the 65,780 choices of five singleton positions satisfy both inequalities below.** The actual five positions are among them. The result is exact. Its interpretation depends on what else could have been chosen. The [selection checks](#how-much-does-choosing-the-test-matter) substantially weaken an argument for design.

The comparison grew out of the [unit count](units.md) and the [number-word exclusion](precedence.md). In direct printed order and under a common substitution key, a pair of words that avoids every shared sign cannot force a single Z13 letter. Extending the words by three letters each guarantees the opposite for the recorded positions. Three is the minimum word length in the number vocabulary. The effect holds regardless of the spelling of any added letters.

## Two measurements

Mark five of the 26 Z32 positions that contain singleton signs. Keep the three repeated pairs fixed. On the printed text the marks are the hook at 8, A at 9, M at 10, E at 27 and the crosshair at 29. All positions below start at one. Count disjoint contiguous blocks in both relative orders, without wrapping or inserting spaces.

* **Minimum coverage m** is the fewest marked positions in a pair of blocks of lengths 10 and 9. The printed marks give m = 2. There are 210 placements. All cover at least two marks. Some cover exactly two.
* **Free placements f** count pairs of starts for RADIANS and INCHES which avoid all marks and admit the three Z32 equalities. The printed marks give f = 38. There are 420 disjoint choices of starts. Of those, 350 satisfy the equalities. Independently, 51 avoid all marks. Exactly 38 pass both tests. Each of these 38 leaves all short-key values available.

If a placement touches a mark, it fixes a letter there and cannot work for every short key. If it avoids the marks, only the three long-message pairs can obstruct substitution. The argument allows different signs to stand for the same letter. It makes no assumption about cycles or word boundaries elsewhere.

| Conditions | Count |
|---|---:|
| Choose five of 26 singleton cells | 65,780 |
| m ≥ 2 | 19,002 |
| m ≥ 2 and f ≥ 38 | 25 |
| Same two inequalities with RADIANS reversed | 30 |
| With only INCHES reversed | 33 |
| With both reversed | 27 |

The printed set itself has 39 free placements for each of those three reversals. The result has little ability to select the direction of either word. Among the 25 qualifying sets with both words forward, two attain exactly 38, while one reaches 59.

## A check using the gaps

In Z32 the six gaps before, between and after the five marks have lengths 7, 0, 0, 16, 1 and 3. The following test works for any nonempty set of marks.

Temporarily remove one mark. This merges its two neighboring gaps, adding one to the sum of their lengths. If a remaining gap has length at least 19, or two different gaps have lengths at least 10 and 9, the blocks can now avoid every remaining mark. Some placement therefore covers at most one original mark. Conversely, any placement covering at most one original mark gives such a deletion. If it covers none, remove any mark. The [Lean gap proof](../src/Zodiac/Intervals/Hiding.lean) proves both directions, including placements next to either end.

Each of the five deletions in the printed arrangement fails to make enough room. For instance, removing the mark at 27 merges 16 and 1 into a gap of 18. The next largest gap has length seven.

For the shorter blocks, call the gap lengths gᵢ. Set aᵢ = max(0,gᵢ−6), bᵢ = max(0,gᵢ−5) and tᵢ = max(0,gᵢ−11). Different gaps contribute Σᵢ≠ⱼ aᵢbⱼ placements. A single gap contributes tᵢ(tᵢ−1), including both word orders. The two usable gaps of lengths 7 and 16 give 1×11 + 10×2 + 5×4 = 51. Checking repeated cells removes 13 of those choices.

## What if the pairs move too?

Choose the five marks anywhere in 32 positions. Before checking letters, 45,620 of 201,376 sets meet m ≥ 2. Just 408 of those still admit at least 38 disjoint 7+6 placements avoiding the marks. The [spacing proof](../src/Zodiac/Intervals/Starts.lean) counts all three populations using a separate representation of the windows. C++ agrees when testing gap lengths directly.

Each set of marks leaves 27 positions, giving C(27,6) × 15 = 4,440,150 arrangements for the three unlabeled pairs. Equivalently, each of the 13,592,880 pair layouts leaves C(26,5) choices. The [exact follow-up](intervals-exact-plan.md) compares these nested restrictions on the repeated pairs using the [interval rules](intervals.md).

| Pair restrictions | Layouts with marks | m ≥ 2 | m ≥ 2 and f ≥ 38 |
|---|---:|---:|---:|
| Any | 894,139,646,400 | 202,559,643,000 | 137,635,560 |
| Intersection, longest span ≥ 30, sum ≥ 50 | 7,867,551,120 | 2,223,221,628 | 3,522,216 |
| Same with sum ≥ 63 | 2,142,125,700 | 630,702,550 | 1,360,803 |
| Sum ≥ 63 rule and pair order 120 | 182,144,820 | 57,336,120 | 139,591 |
| Unordered spans 8, 25 and 30 | 13,156,000 | 3,963,102 | 9,489 |
| All three printed pairs fixed | 65,780 | 19,002 | 25 |

In [sets.tsv](results/intervals/sets.tsv) each row naming a set includes the number of placements before checking letters and then four counts of qualifying pairings. In population rows the first two numeric results are the full population and the number with m ≥ 2. The remaining entries in those rows are placeholders. The two measurements and the broad interval conditions are positively associated. Among layouts with the broad Z32 spacing rule, 0.0448% meet both placement thresholds. Across all layouts the figure is 0.0154%. Multiplying marginal frequencies would miss that dependency.

The [shuffled samples](results/intervals/controls.tsv) had 1,267 hits on the two placement thresholds together, close to the exact expectation of 1,291.3. None also met the broad rules for both messages. This zero is expected. With independent uniform orders the mean in that batch is just 0.12, obtained as 8,388,608 × 3,522,216 / (894,139,646,400 × 275). Stacking retrospective conditions can make a layout look exceptional without providing a key.

## How much does choosing the test matter?

The [sensitivity plan](intervals-ranks-plan.md) records the choices tried after seeing the 25. For each set s count D(s), the sets that do at least as well on **both** measurements as s. Then count R(s), the sets t such that D(t) ≤ D(s). This gives every set a chance to choose its own two observed thresholds. Counts include ties and the original set.

Next minimize R separately for each set over 36 choices of extra lengths, one through six on each word. Finally include both possible directions for each word, zero or one letter substitution and all four directions of the inequalities. This gives 1,152 settings. A mismatch between two covered copies of a repeated sign costs one substitution. The two family columns count sets whose best R across the family is as small as the printed set's best R or smaller.

| Reference population | Sets | D at printed thresholds | R | Best of 36 | Best of 1,152 |
|---|---:|---:|---:|---:|---:|
| All singleton sets | 65,780 | 25 | 96 | 841 | 2,130 |
| Three capitals, two other signs | 25,025 | 6 | 21 | 188 | 660 |
| Hook and crosshair fixed, three capitals | 455 | 3 | 9 | 57 | 139 |
| Three marks above and two below | 22,308 | 13 | 48 | 364 | 618 |
| Hook and crosshair fixed, three capitals in five columns | 10 | 3 | 3 | 5 | 9 |

The capital-letter classification is the same as in the [earlier masked-position experiment](layout.md). The final row additionally conditions on the narrow column band already noticed. In the 455-set comparison the three marks to be chosen are a subset of 15 eligible capitals. Labeling them A, E and M in six ways gives the 2,730 possibilities in the earlier study. Neither measurement distinguishes those six labelings.

### A small certificate for the corrected rank

With the hook and crosshair fixed, consider the disjoint 10+9 block starts (9,19), (1,11), (19,1) and (10,20). For each of the 455 choices one of these four covers at most two marks. In each coverage group the best three free counts are

| Minimum coverage | Three highest free counts | Next highest |
|---:|---|---:|
| 0 | 76, 75, 72 | ≤ 62 |
| 1 | 62, 62, 62 | 61 |
| 2 | 49, 48, 38 | 26 |

For D ≤ 3, a set guaranteeing zero needs at least 63 free placements. A set guaranteeing one needs 62. A set guaranteeing two needs 27. In each row exactly three sets exceed or meet the corresponding threshold. For example, for coverage two none scores between 27 and 37. This gives R = 9. The [Lean proof](../src/Zodiac/Intervals/Ranks.lean) verifies the thresholds and total against the definition in [Comparison.lean](../src/Zodiac/Intervals/Comparison.lean).

The uncorrected result of 3/455 becomes 9/455 for cutoff selection, 57/455 for extra lengths and 139/455 when the larger family is considered. The latter is about 31%. The broader group includes choices with limited historical support. The table shows sensitivity to the test family. No row corrects for all ideas tried over the history of these ciphers. There is no calibrated probability of intentional linkage here.

The [rank table](results/intervals/rank.tsv) uses mode bits 1 and 2 to reverse the first and second words and 4 for one permitted mismatch. Direction bits 1 and 2 favor a smaller minimum coverage and a smaller free count respectively. The row with index 448 is the original comparison. In the family summary rows, the first reported setting wins ties. The last column counts sets whose best R is at most the printed R for the original test.

## Verification

Lean checks the input [transcription](../src/Zodiac/Intervals/Transcription.lean), the [fixed-pair counts](../src/Zodiac/Intervals/Fixed.lean), the gap criterion, the unrestricted spacing count and the 455-set threshold rank. It proves the [integer representation](../src/Zodiac/Intervals/Digits.lean) by putting one Boolean per base-512 digit. Intersection and union operate on the corresponding digits. Since 512 is congruent to one modulo 511, and fewer than 511 positions are encoded, the remainder counts true digits exactly. The [subset proof](../src/Zodiac/Intervals/Sweep.lean) keeps track of windows touched once or twice and windows still free.

The counts for moving pairs, other families, reversals and simulations come from C++. [Set tests](../tests/intervals/sets.cpp) check the compact masks against direct word placement and the [rank tests](../tests/intervals/rank.cpp) check cumulative counts against pairwise comparisons. To reproduce after the [standard build](methods.md), run

```sh
cmake --build build --parallel 4 --target interval_sets interval_rank test_interval_sets test_interval_rank
out=research/results/intervals
OMP_NUM_THREADS=8 build/interval_sets > "$out/sets.tsv"
OMP_NUM_THREADS=5 build/interval_rank > "$out/rank.tsv"
ctest --test-dir build -R '^interval_' --output-on-failure
lake build Zodiac.Intervals.Fixed Zodiac.Intervals.Hiding Zodiac.Intervals.Starts Zodiac.Intervals.Ranks
```
