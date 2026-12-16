# A swap changes the lower bound

The proposed short reading I AM NOT ONLY MAN has **exactly three** possible spellings on the Z13 signs within two edits. The [earlier argument](precedence.md) about substitutions remains valid. Once a swap is allowed there is a third reading, and with it an exact fit for both long word blocks. The spelling has weak historical support.

## What the proof covers

[Lean statements](../src/Zodiac/Typos/Statements.lean) refer to printed order, a shared direct substitution, and a number immediately preceding each of RADIANS and INCHES, with the two blocks disjoint. Unused long positions may have arbitrary letters. A number is any nonempty string of the [29 listed words](../src/Zodiac/Numbers/Statements.lean), even if the composition makes little sense. Both messages may start independently on each cyclic list of signs. A skip counts each unused sign passed on the way to the next occurrence of the same plaintext letter within one message.

Numbering cells from 1, every shortest edit path replaces the L in cell 9 with O. The other operation is one of the following, in either order with that replacement.

| Other operation | Literal short text | Exact forward layouts | Exact reversed layouts |
|---|---|---:|---:|
| Replace I at 1 with A | AAMNOTONOYMAN | 0 | 0 |
| Replace A at 12 with I | IAMNOTONOYMIN | 0 | 0 |
| Swap 1 and 2 | AIMNOTONOYMAN | 72 | 82 |

[The path proof](../src/Zodiac/Typos/Cells.lean) carries both edit letters as unknowns. It drops a path only for the wrong length or a disagreement between fixed cells of one sign. This leaves six operation pairs. [The reading proof](../src/Zodiac/Typos/Readings.lean) solves their remaining equalities, constructs all three possibilities, and proves that only the swap survives intact forward numbers. In particular an insertion and deletion cannot work even when they are far apart. The last two columns are C++ counts for single number words. Reversed means reversing the letters of each number alone.

### Why the forward blocks require five skips

Suppose four suffice. Then the swap is necessary, so the short text already fixes both formerly unknown letters. The [earlier distribution of allowed units](turns.md) and the length of the blocks leave [only one possible layout](../src/Zodiac/Typos/Layout.lean). RADIANS must start at 24 and INCHES at 15. Cell 9 is A, which is absent from every number. This prevents the earlier number extending back to cell 9. Exactly three letters are available immediately before RADIANS, at most five before INCHES. Two number words need at least six letters.

The short A and N cycles [consume all four skips](../src/Zodiac/Typos/Limits.lean). A new sign for O or N in the candidate number cells would require additional skips. At 14 the sign also occurs at 6, so the E already needed at 19 cannot occur at 14 without an additional skip. The [remaining finite check](../src/Zodiac/Typos/Minimum.lean) forces SIX twice. That gives X at 14 and 23. To get from X at 6 back to the same sign at 14 with zero skipped signs, the different X sign at 23 would need to occur between them. It does not. A [five-skip witness](../src/Zodiac/Typos/Witness.lean) proves sharpness. Its unassigned letters are filler. Reversing the numbers gives a four-skip counterexample in the C++ search.

## Allowing another edit in Z32

The [plan](edit-paths-plan.md) fixes one number token per block for this search. A placement is a short spelling, the intended number pair, two starts and two literal blocks. Identical written blocks from equivalent edit sites for the same pair count once. Different token interpretations may produce identical ciphertext constraints. Counts measure flexibility, with no likelihood attached.

| At most four skips | Forward | Reversed |
|---|---:|---:|
| No change to either block | 0 | 1 |
| One change with both units intact, including ambiguous boundaries | 189 | 307 |
| One change in a unit only | 401 | 1,004 |
| Swap across the number and unit | 1 | 1 |

Among 591 forward placements with an edit, 67 need only three skips. All 67 change one of the units. Of the 189 keeping the units, 188 use the short AI swap. The remaining placement has IAMNOTONOYMIN with TWESTY in place of TWENTY, the same exception found in the [substitution search](numbers.md). Of the 189, 13 insert a letter at a boundary that can also be assigned to the unit. No four-skip forward placement depends on an insertion strictly inside a number.

The [solved-text alignment](../data/solutions/edits.tsv) has 20 substitution events, one missing I and one extra R. No adjacent swap appears among those proposed spelling corrections. Transpositions in the [Z340 reading order](../data/sources.md) are a separate issue. In the forward four-skip set with intact units, four placements delete I and one substitutes H for N. All five use the AI opening. None of the 22 aligned events substitutes O for L. A sample this small cannot rule out unseen errors or distinguish spelling, copying and encryption mistakes. The sole example of an I deletion comes from EXPERENCE. The sole N to H example comes from SOOHER.

As controls, ALFREDENEUMAN has two legal readings one edit away and another 227 at two. AIMNOTONORMAN is legal without edits and has 100 further readings at one and 3,829 at two. The exact control has 72 forward layouts and 82 reversed, like the swapped candidate. Neither admits a forward layout within four skips. THISISTHEZODIAC, which is 15 letters, cannot match with two deletions. These controls differ in initial fit and do not constitute a random sample.

## Reproduction

[Short paths](results/edit-paths/readings.tsv), [counts](results/edit-paths/distribution.tsv), [retained placements](results/edit-paths/within.tsv) and [alignment counts](results/edit-paths/changes.tsv) are local tables. The detailed placement file keeps all exact blocks for the three main readings and all single-edit layouts within four. The final cost bin groups values of six and above. The [independent check](../src/typos/compare.py) recalculates every one of those costs by enumerating cyclic permutations, checks the edits and matches their counts against the grouped output. The short control marked with a star aggregates all spellings of one edit distance.

```sh
out=research/results/edit-paths
OMP_NUM_THREADS=8 build/edit_paths "$out/readings.tsv" "$out/distribution.tsv" "$out/within.tsv"
python3 -m src.typos.compare "$out"
```
