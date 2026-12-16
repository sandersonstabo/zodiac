# Reconstructing the two printed messages

The [masked-letter test](hidden.md) uses the order of signs in Z13 to recover three shared capitals at particular positions in Z32. The reverse direction is also possible. With Z32 visible, **one out of 272,160 arrangements gives the printed Z13** if we retain the three circled positions and the parity of the hook and add the Z340 order check described below. These are facts about printed signs under rules selected on those signs. They give no reading of a single plaintext letter.

## First hide the three capitals in Z32

Keep the two shared noncapital marks and require both [alternating orders](ends.md), both directed spacings and at least four matches under one cyclic shift of the 13 singleton columns. A placement specifies the three capital letters and their sites. Count it once even if more than one rotation works. Leave column width and powers of two out of these tests.

The following [enumeration](results/ends/shuffled.tsv) permutes Z13 while keeping each sign's total. Each row imposes its own restrictions. The final column counts cases in which the only surviving placement is exactly A at 9, M at 10 and E at 27.

| What stays fixed in Z13 besides counts | Inputs | Any placement | Just one | Real placement among them | Only the real placement |
| --- | ---: | ---: | ---: | ---: | ---: |
| Nothing | 129,729,600 | 2,663,424 | 1,841,736 | 3,502 | 755 |
| Hook and crosshair sites | 831,600 | 53,352 | 48,492 | 104 | 101 |
| Circled sites | 453,600 | 11,808 | 7,212 | 41 | 13 |
| All three noncapital signs in place | 5,040 | 264 | 180 | 2 | 2 |
| Frequency class at each site | 2,160 | 48 | 36 | 1 | 1 |

Of the two inputs in the penultimate row, one is the actual Z13, `AENz0K0M0[NAM`. The other is `AEKz0N0M0[NAM`, exchanging N at position 3 and K at position 6. Both have the common signs at positions 1, 2, 4 and 8. The second requires four inversions from the Z340 prediction. A single adjacent exchange suffices for the first.

### Where the 755 come from

The two special marks each have one possible shift. If those shifts differ, a placement must match all three capitals and one mark. When the shifts coincide it can get by with two capitals. The [reverse enumeration](results/ends/inverse.tsv) gives the following breakdown for the 3,502 inputs admitting the real placement.

| Distinct shifts for the two marks | Admits real placement | Only real | Admits real and near Z340 | Only real and near Z340 |
| --- | ---: | ---: | ---: | ---: |
| Yes | 984 | 718 | 221 | 139 |
| No | 2,518 | 37 | 984 | 8 |
| Either | 3,502 | 755 | 1,205 | 147 |

Near Z340 means at most one inversion in the six common signs after alternating the ends of the **full** first-occurrence list of Z340. All 1,205 also pass the weaker limit of two inversions if the filtering is done before alternating. Of the 147 unique reconstructions near Z340, 21 also retain the common first appearances at 1, 2, 4 and 8. Perfect agreement with Z340 occurs on 320 inputs. All use coincident shifts. Only two of those 320 recover exactly one placement, and neither retains the powers of two.

Adding a requirement that the five signs fit within five printed columns leaves 337,188 inputs with a placement, 174,408 with exactly one and 1,177 uniquely recovering the real one. The added condition can make an ambiguous solution unique. All 3,502 still admit the real placement because it already satisfies the width condition.

### Does the result depend on the special marks?

Reassign the two marks to any two of the eleven noncapital singleton sites in Z32, keeping the Z13 positions fixed. Of [110 ordered choices](results/ends/marks.tsv), 102 fail entirely, five yield one placement, two yield two and one yields 39. Holding the crosshair at 29, a hook at 4, 5 or 8 gives only the real capital placement. A hook at 7 gives it among 39. With the width restriction only the printed choice of marks remains.

For a [language control](results/ends/fragments.tsv), use every 13-letter plaintext window in the solved messages with the multiplicities of Z13. Assign the two special roles to two of four singletons in 12 ways. There are 20 starts from Z408 and 35 from Z340. Four of 240 assignments in Z408, across four starts, give exactly one placement. In Z340, six of 420 give one, one gives two and one gives three, across seven starts in total. With the width restriction just one assignment in Z340 gives any placement. The same fragment contributes twelve assignments and consecutive windows can overlap.

## Now hide Z13

Fix all of Z32. Permit every rearrangement of the signs of Z13. Retain both order predictions and at least four exact column matches. **Remove both spacing checks.** The [Lean argument](../src/Zodiac/Ends/Frame.lean) explains why they follow for the printed placement when the two shifts differ. For clarity, `0` represents a circled eight, `z` the crosshair and `[` the hook. All position numbers here start at one.

| Additional facts given | Arrangements | Both orders alone | Four columns alone | All three tests | Also near Z340 |
| --- | ---: | ---: | ---: | ---: | ---: |
| None | 129,729,600 | 261,516 | 1,397,760 | 6,482 | 2,531 |
| Circled signs at 5, 7, 9 | 453,600 | 1,440 | 6,060 | 93 | 36 |
| Also hook even | 272,160 | 637 | 3,660 | 4 | 1 |
| Also crosshair even | 151,200 | 583 | 2,340 | 2 | 1 |
| Also K even | 75,600 | 321 | 1,170 | 1 | 1 |
| Also E even | 32,400 | 135 | 534 | 1 | 1 |
| Also the frequency class at each site | 2,160 | 12 | 24 | 1 | 1 |

The [full tally](results/ends/column-totals.tsv) reports all seven nested masks. Its `prior` column is the maximum number of inversions allowed. A limit of 15 permits all permutations of six signs. The `minimum` column is the required number of column matches. The [49 combinations](results/ends/rebuild.tsv) include all subsets of the four singletons with the circled positions fixed, sliding at step two, or free, then the exact frequency pattern. Among the 272,160 choices with just the hook even and the circled positions fixed, these four survive.

| Z13 arrangement | Z340 inversions | Same shift for the two special marks |
| --- | ---: | --- |
| `AENz0K0M0[NAM` | 1 | No |
| `AEKz0N0M0[NAM` | 4 | No |
| `AEzN0K0M0[AMN` | 2 | Yes |
| `AEzK0N0M0[AMN` | 3 | Yes |

With the circled signs fixed, no choice of singleton parity that leaves out the hook gives uniqueness even after adding Z340. Requiring all four singletons even while allowing the circled group to slide still gives two near Z340. The survivor other than the printed Z13 is `AENzNK0M0[0AM`. Requiring just K and the special marks even admits that same pair. Removing K as well admits a third, `AENzKN0M0[0AM`.

### What forces the result

1. With distinct shifts, the [frame theorem](../src/Zodiac/Ends/Frame.lean) forces AE at the start, AM at the end, rotation six and either the crosshair at 4 or the hook at 11. An even hook eliminates 11.
2. The [full order](../src/Zodiac/Ends/Mismatch.lean) now puts M and the hook last in the list of first appearances. Exact Z340 agreement is impossible. The only way to stay within one adjacent swap is to exchange M and K.
3. With an even hook, Z340 and the full order forbid a crosshair in the first three places. If both marks align, their only possible positions respecting the reduced order have the crosshair at 1, 3 or 5. Position 5 is occupied. This [forces distinct shifts](../src/Zodiac/Ends/Minimum.lean). Alternatively both marks on even sites and the reduced order suffice without Z340.
4. Five positions remain for K, M, the hook and two copies of N. There are 60 arrangements. The [historical condition](../src/Zodiac/Ends/History.lean) or the [three even positions](../src/Zodiac/Ends/Rebuild.lean) leave exactly the printed text. The former uses no parity clues for K or the crosshair. The latter uses no predecessor cipher.

The [direct counts](results/ends/recheck.tsv) check sensitivity to dropping either order. With the circled sites fixed and K and the special marks even, retaining the full order and columns gives 13 answers. Retaining the reduced order and columns gives three. Both orders without columns leave 321.

## Independent checks and scope

The [C++ search](../src/ends/randomization.cpp) treats the order of the three doubles and two non-mark singles as interchangeable until restoring their identities, reducing the 129,729,600 inputs to 10,810,800 cases with twelve label assignments each. The [Python search](../src/ends/inverse.py) starts from the opposite end. It forces every subset of four real matches at each rotation, fills the other nine cells in every possible way and merges duplicates. It independently recovers placements for every surviving input and checks all the grouped counts for inputs admitting the real one. The [tests](../tests/ends/placement.cpp) also enumerate the 27,300 placements directly for sample inputs. A [second Python pass](../src/ends/rebuild.py) removes the spacing tests. For the smaller masks it enumerates the allowed Z13 arrangements directly and compares the recovered sets.

For example, to count the hook-only mask, choose any of six even sites for the hook. Of the nine cells left, choose three for E, K and the crosshair. That gives 504 patterns. Arranging those three signs gives a factor of six, and arranging the three pairs gives 6! / 8 = 90. The [Lean count](../src/Zodiac/Ends/Population.lean) uses a [bijection](../src/Zodiac/Ends/Grouping.lean) to justify multiplying the counts. A [separate C++ census](../src/ends/columns.cpp) tries every arrangement even when the spacings fail and checks the [perfect-column case](exact-columns.md).

The [first plan](shape-order-plan.md), [inverse plan](mask-reverse-plan.md) and [relaxation plan](rebuild-plan.md) specify the successive variants. These alternatives were examined because aspects of the real pair had already been noticed. None of the counts accounts for the many other ways to choose rows, orders, offsets and signs. They are conditional counts, unsuitable as odds of intentional design. The strongest test would predict a fact about the plaintext or an independent document.

```sh
d=research/results/ends
cmake --build build --target masked_order column_scores
for mode in shuffled marks fragments
do
  build/masked_order "$mode" > "$d/$mode.tsv"
done
python3 -B src/ends/inverse.py data "$d"
python3 -B src/ends/rebuild.py data "$d"
build/column_scores > "$d/column-scores.tsv"
python3 -B src/ends/exact.py data "$d"
PYTHONPATH=src/ends python3 -B -m unittest discover -s tests/ends
```
