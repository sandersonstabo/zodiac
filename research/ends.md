# What the order of the five shared signs predicts

In the [four transcriptions](../data/sources.md), keeping one copy of each sign in order of first appearance gives two short lists of interest.

| Operation | Z13 | Z32 |
| --- | --- | --- |
| All first appearances | `AENz0KM[` | `C9J\|#Ok[AMf8?RTGX6FDVj%HELzPW` |
| Only signs common to Z13 and Z32 | `AEzM[` | `[AMEz` |
| Only signs in every message | `AEzM` | `AMEz` |

Take the last sign of `AEzM[`, then the first of what is left, continuing alternately. The result is **`[AMEz`**, exactly the order printed in Z32. The same operation on all eight signs gives `[AMEKN0z`. Remove the private signs K, N and 0 afterwards and the order is again exact. The hook is `[`, the crosshair is `z` and each circled glyph is transcribed as `0`.

The [inverse](../src/Zodiac/Ends/Proof.lean) reads the even positions of the output in order and then the odd positions in reverse, numbering from one. Lean proves both compositions are the identity for any list length. This operation rearranges a list of **distinct signs**. By itself it gives no route through all 13 or 32 cells and no plaintext letter.

The order caught my attention after looking at both ciphers. The [initial checks](ends-plan.md) and [chronological checks](chain-plan.md) document what was already visible. The most useful consequence is a [reconstruction of three covered capital letters](hidden.md). A reverse implication in that experiment accounts for several apparent coincidences.

## How many variations work?

The following alternatives use the same five signs in the same five positions in Z32. There are 120 possible permutations. The [four spacing matches](../src/Zodiac/Marginal/Orders.lean) require a directed pair one place apart and another two places apart in both printed messages.

| Cumulative choices | Attainable orders | Among the four |
| --- | ---: | ---: |
| Alternate right and left on the first occurrences of the five | 1 | 1 |
| Either direction on input and output, allowing identity, alternation and its inverse | 10 | 2 |
| Allow last occurrences too | 18 | 2 |
| Allow selection of shared signs either before or after the operation | 26 | 2 |
| Allow any cyclic starting point on the result | 70 | 4 |

The actual order and `AEzM[` are in the first group of ten. The other two spacing matches, `AM[Ez` and `zAEM[`, enter only with rotations. Holding the hook and crosshair fixed reduces the 120 labelings of Z32 to six, of which only the original passes the spacing test. See [all orders](results/ends/arrangements.tsv) and [fixed sign controls](results/ends/last.tsv).

The methods of selecting the five signs agree for 12 of the 56 choices of five out of eight. If the five must include three singleton and two doubled signs in Z13, they agree for four out of 12. Thus the two hits share information. Four subsets keep the first four signs of the full output together, two if one also requires the observed frequencies. The [subset enumeration](results/ends/subsets.tsv) distinguishes these conditions.

## From one message to the next

The six signs Z340 shares with Z13 occur first in printed Z340 in the order `ENKMzA`. Alternating the two ends of that list gives `AEzNMK`. Using the full list of 63 signs before selecting the six gives **`AENzMK`**. The observed sequence in Z13 is **`AENzKM`**. These predictions are respectively two and one pair inversions away. In contrast, applying the accepted Z340 reading route before the comparison yields `MANKEz` with the full rule. Keep printed and deciphered order separate.

| Earlier message | Later message | Shared signs | Inversions, full list first | Inversions, shared signs first |
| --- | --- | ---: | ---: | ---: |
| Z408 | Z340 | 47 | 534 | 528 |
| Z408 | Z13 | 6 | 4 | 9 |
| Z408 | Z32 | 25 | 166 | 158 |
| Z340 | Z13 | 6 | 1 | 2 |
| Z340 | Z32 | 27 | 181 | 177 |
| Z13 | Z32 | 5 | 0 | 0 |

For each [pair](results/ends/pairs.tsv) an inversion counts a pair of signs whose predicted and actual relative orders disagree. The [other chronological triples](results/ends/triples.tsv) all miss by at least four inversions in total. Large lists give more opportunities for inversions, so the raw totals are unsuitable as cross-length significance scores.

The four signs in **all four** messages first occur in Z13 at positions 1, 2, 4 and 8. The hook first occurs at 10. On this [intersection](results/ends/intersection.tsv) the full-list predictions go `zEAM` instead of `EMzA` from Z408 to Z340, `AEzM` exactly from Z340 to Z13 and `AMEz` exactly from Z13 to Z32. The first comparison misses by three of six inversions. Alternating just these four signs on the last transition predicts `MAzE`, also wrong.

## Keep both outer ciphers fixed

Assign all eight labels bijectively to the existing eight sign types of Z13, preserving exactly which positions repeat. Both comparisons change with that assignment. Require Z340 to predict the sign order in Z13 to within one adjacent interchange and Z13 to predict Z32 exactly, always using the full lists.

| Restrictions on relabeling Z13 | Assignments | First within one | Second exact | Both exact | Meets both thresholds | At most one inversion total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| None | 40,320 | 336 | 336 | 5 | 17 | 26 |
| Keep the three noncapital signs fixed | 120 | 4 | 20 | 0 | 2 | 3 |
| Retain the frequency of each sign | 144 | 4 | 3 | 0 | 1 | 1 |
| Both | 12 | 1 | 2 | 0 | 1 | 1 |

The only one of the 17 that preserves each frequency is the original. Under the shared-list rule the first transition requires a two-inversion tolerance. That lets 120 assignments pass both thresholds. Taking the better of either consistent rule at tolerance one on the first transition lets 75 pass, or 78 if the single error can fall on either transition. The [full comparison](results/ends/relabel.tsv) includes the other conditioning choices. The [shortlist](results/ends/nearest.tsv) includes cases with at most one total error under either rule.

[Lean](../src/Zodiac/Ends/Labelings.lean) proves the main full-list counts by generating the six possibilities on the incoming side and inserting the two missing signs. It proves that removing and reinserting those signs loses no admissible order and produces no duplicates. The [denominators](../src/Zodiac/Ends/Denominators.lean) follow by reconstructing each constrained permutation from its freely assignable groups.

## Keep Z13 fixed instead

Independently permuting the labels in both outer messages gives 720 × 120 relative orders for a fixed rule. With six signs on the left, the exact order and its five adjacent exchanges give six successes out of 86,400 if the other side is exact. Letting the error fall on either side gives ten. With the six positions in the Z340 list held fixed and either choice of rule allowed, those counts become ten and eighteen. The two rules give the same prediction on the Z32 side.

If the six positions in Z340 are free too, there are 67,945,521 subsets. Alternating from the ends generates only 32 possible rank sequences because each selected element is either the greatest or least of the remaining selected ranks. The [position calculation](../src/ends/hidden.py) accumulates their exact multiplicities, allowing picked or skipped positions in order of removal. With either rule and the Z32 match exact, the fraction within one error at the first transition is 747,568,844 / 5,870,493,014,400. See the [distribution](results/ends/patterns.tsv) and [counts](results/ends/independent.tsv). None of these fractions includes the search for an interesting operation in the first place.

## Short windows of solved messages

Within each solved message use all nonoverlapping pairs of 13 and 32 cells sharing exactly five signs, each single in the long fragment. Z408 uses its first 390 letters. The simple rule alternates ends on first appearances of just the shared signs. The broader family allows both timings of selection, first or last appearances and either direction, with no cyclic shifts.

| Source | Eligible pairs | Exact order | Short starts with any exact match | Broader family |
| --- | ---: | ---: | ---: | ---: |
| Z408 | 8,281 | 90 | 27/378 | 1,310 |
| Z340 printed | 3,987 | 39 | 11/295 | 635 |
| Z340 reading order | 3,080 | 2 | 2/292 | 501 |
| Z408 simplified short fragment | 762 | 14 | 4/20 | 175 |
| Z340 simplified short fragment | 291 | 8 | 2/33 | 76 |

Simplification gives each distinct letter one sign in the short fragment and requires the same multiplicities as Z13. Nearby windows can reproduce a single match dozens of times. The [breakdown](results/ends/windows.tsv) includes means across starts, direction and number of signs. These results do not establish a reproducible author rule.

## Prior work and reproduction

I checked the [encyclopedia of observations](https://zodiackillerciphers.com/wiki/index.php?title=Encyclopedia_of_observations), the [joint Z13 and Z32 report](https://github.com/winchxyz/zodiac-z13-z32/blob/main/REPORT.md) and the [Zodiac archive](https://thezodiacarchive.com/findings). The familiar visible symmetries, repeated signs and comparisons across messages predate this exercise. I did not find this specific two-transition calculation in the material reviewed. That leaves priority open.

```sh
d=research/results/ends
python3 -B src/ends/census.py data "$d"
python3 -B src/ends/chain.py data "$d"
python3 -B src/ends/hidden.py data "$d"
PYTHONPATH=src/ends python3 -B -m unittest discover -s tests/ends
```
