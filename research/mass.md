# Weighting complete pairs of messages

**The ranking of word placements depends on what is counted.** The [earlier study](units.md) gives a Z13 text one vote whenever it permits at least one completion. Here a different Z32 completion earns another vote. The comparison keeps the [planned assumptions](mass-plan.md). A single substitution maps visible signs in both messages to uppercase letters. The stricter model also requires the same rotation for each letter in both printed orders, allowing fresh starting points.

| RADIANS start | INCHES start | Distinct Z13 texts | Distinct pairs of texts | Rank by pairs |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 13 | 15,499,169,280 | 116,050,009,926,071,032,903,449,600 | 1 |
| 10 | 26 | 2,848,384 | 9,961,120,760,981,015,106,082,816 | 2 |
| 26 | 7 | 6,069 | 6,991,169,144,831,726,656,592,384 | 21 |
| 12 | 19 | 18,966,565,440 | 5,479,256,545,587,066,308,330,880 | 58–63 |
| 12 | 20 | 18,966,565,440 | 5,479,256,545,587,066,308,330,880 | 58–63 |

There are 119 nonempty placements among 420. Positions start at 1 on the joined Z32 rows. At starts 1 and 13 both words put N on the O sign, at positions 6 and 14. The two words fix only twelve distinct signs. This saves one letter assignment and accounts for part of the advantage. That placement makes up 14.98% of matching rotating keys and 5.78% under substitution alone. It is one of four tied leaders under substitution. At starts 26 and 7 the units determine all five shared signs, so only three short-message variables are left. [Those 6,069 readings](narrow.md) fail to stand out on a language test.

## The union of all placements

| Model | All assignments | Assignments containing both words |
| --- | ---: | ---: |
| Shared substitution | 1,901,722,457,268,488,241,418,827,816,020,396,748,021,170,176 | 344,910,258,992,801,176,694,172,215,296 |
| Shared cycles | 6,239,981,932,845,688,286,980,743,475,323,657,039,052,800 | 774,881,168,688,972,177,317,949,564 |

Each key gives one pair of strings and conversely because all 32 distinct signs occur in at least one message. Each pair is counted once even when a word occurs several times. The fractions are approximately 1.814 × 10⁻¹⁶ and 1.242 × 10⁻¹⁶ respectively. The second is 68.47% of the first. These are fractions of uniformly weighted keys. Actual prose, especially prose selected for its subject, has a different distribution. The figures do not estimate the probability that either word was intended.

Exactly 11,029,756,926,637,463,508 matching rotating keys have multiple pairs of starts. That is about one in 70 million matching keys. Adding the per-placement counts instead of taking their union would count 11,029,756,931,297,492,628 extra pairs, because 2,330,014,560 keys have two occurrences of each word. The [full table](results/mass/population.tsv) gives counts by number of selected occurrences, actual frequency and individual starts. Missing starts are inconsistent even under direct substitution. The [old-sign marginals](results/mass/letters.tsv) fix one old assignment at a time. Each of the 17 letters absent from the units has exactly the count shown for B by alphabet symmetry.

Under shared cycles every match assigns the circled sign a letter outside both unit words. Z13 signs N and M can take R, C, H, E or a letter absent from the two words. Z13 sign A can additionally take N and S. These are separate marginal possibilities. They cannot in general be combined arbitrarily.

## A counterexample from ordinary books

The [word experiment](word-edits.md) gave 48 different repaired Z13 strings, including some that require a backward unit word. Of these, 46 give at least one forward placement. The smallest positive count at a single placement is 173,794,000,464,000 pairs. The largest is 139,793,288,198,256,000. The largest is the unique placement in the [coffee example](multiplicity.md). The [control table](results/mass/readings.tsv) numbers readings from 1 in ASCII order. Its total column counts rotating completions before requiring units. The rotation and direct columns count completions with both units, and the last three columns refer to rotating placements.

## Method and checks

The [counter](../src/mass/counter.hpp) checks every possible group on a [ten-sign set](multiplicity.md). For each legal group it checks that adjoining all individually available outside signs together is legal. This makes the remaining choices independent for every assignment to those ten signs. Repeat with the earlier set of eleven signs as a check.

For each of 334 legal partitions into letter groups, count distinct letter assignments respecting the fixed letters and excluding conflicts with the other pinned signs. The general case iterates over letters available to some groups and records the number of ways to fill each subset of groups. Letters available to every remaining group finish the assignment by a falling factorial. Multiply by the numbers of choices for the unassigned signs, then add over partitions. All counts use integer arithmetic.

The two ordinary words have neither overlapping occurrences nor a way to contain one another. The [enumerator](../src/mass/appearances.hpp) selects disjoint occurrences and rejects inconsistent sign assignments. It visits 3,122 compatible masks before enforcing rotations, including the empty mask. If a text has r and s actual occurrences, the number of ways to select a and b is the product of two binomial coefficients. Binomial inversion in both variables yields the actual frequencies. [Lean proves the inversion](../src/Zodiac/Appearances/Inversion.lean) for arbitrary occurrence lists. The numerical population table is computed by C++. The Lean theorem does not check the entire table.

The ten- and eleven-sign methods reproduce all three output files byte for byte. The unrestricted count agrees with the [original denominator](rotations.md). Both methods agree with the [earlier placement support](results/units/population.tsv) about exactly which starts are possible. The [tests](../tests/mass/counter.cpp) check 12,000 lists of permitted letters against direct assignment and six small cipher pairs by decoding every key. They include both multiple appearances and preassigned letters.

## Reproduction

Use the release build and the [word-edit outputs](word-edits.md#checks-and-reproduction).

```sh
out=build/outputs/mass
mkdir -p "$out"
for size in 10 11
do
  build/mass "$size" population > "$out/population-$size.tsv"
  OMP_NUM_THREADS=3 build/mass "$size" letters > "$out/letters-$size.tsv"
  awk -F'\t' 'FNR>1{print $5}' build/outputs/word-edits/*-matches.tsv |
    build/mass "$size" readings > "$out/readings-$size.tsv"
done
```
