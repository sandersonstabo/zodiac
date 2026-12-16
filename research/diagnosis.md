# A unique deletion can remove a perfectly ordinary word

In Z408, the A in **OFF WITH A GIRL** is the only position out of 32 whose removal restores strict common rotations for one pair of fragments. The original signs and the reading are already known. This is one of five examples of a repeated sign singled out in unmodified passages. The examples count three source positions. The result directly affects how to interpret the [unique O deletion](copied-sign.md).

## Use genuine signs and genuine readings

The [design](diagnosis-plan.md) uses disjoint 13-sign and 32-sign fragments X and Y within each of three views. Use the first 390 of Z408, Z340 in recovered reading order and Z340 in printed order. Share exactly five distinct signs. Neither fragment has to come first in the source. Retain the [literal letters](../data/sources.md), including discrepancies with standard spelling. Each letter may use a cycle of any length and start anywhere in each fragment. It must use the same order in both.

For a pair that fails, erase a single position from one fragment and its known letter. The other fragment stays fixed. Each surviving sign retains its value. Only the erased letter can change its rotation status, by the [cut theorem](../src/Zodiac/Diagnosis/Cut.lean). When two or more letters fail there is no single repair. Otherwise try each position belonging to the failing letter and refit its cycle. Count distinct positions and distinct repaired strings separately, since adjacent equal signs give the same string.

| Group | Pairs | Pass intact | Some X cut | Some Y cut | One Y position | One Y string | One Y position, repeated sign |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| All | 59,273 | 7,345 | 4,477 | 6,905 | 2,488 | 2,793 | 1,127 |
| Y has three doubletons and 26 singletons | 3,025 | 845 | 551 | 702 | 169 | 259 | 18 |
| All shared signs single in Y | 15,348 | 3,130 | 1,944 | 2,205 | 811 | 997 | 286 |
| X has at most ten signs | 3,154 | 37 | 45 | 16 | 14 | 14 | 2 |
| Both Y requirements | 1,407 | 334 | 327 | 348 | 101 | 144 | 5 |
| Both Y requirements and X at most ten | 46 | 0 | 3 | 3 | 3 | 3 | 0 |

Each row counts pairs of windows. The rows overlap, as do adjacent starts. Both Z340 views use the same message. A pair can allow both an X and a Y cut. The last column requires exactly one working Y position among **all** 32, which must be a site of a repeated sign. There is no assumption that the writer never made real copying errors. A false positive here means calling for an insertion to be undone when the experiment introduced none.

## The five examples

These are all the last-column cases for the 1,407 pairs matching both Y requirements. The [Lean statement](../src/Zodiac/Diagnosis/Witnesses.lean) lists the five examples with zero-based indices. All numbers in this table start at one. The [proof](../src/Zodiac/Diagnosis/FalsePositive.lean) covers unchanged readings and every possible deletion, including cuts at singletons, for any key yielding the known letters in both remaining fragments.

| View | X starts | Y start | Local Y cut | Source site | Reading there |
| --- | --- | ---: | ---: | ---: | --- |
| Z408 | 218 | 247 | 30 | 276 | A |
| Z408 | 256, 258 | 198 | 11 | 208 | A |
| Z340 printed | 303, 304 | 250 | 8 | 257 | E |

For example, starting Y at 198 puts the two copies of the sign labelled 8 at 11 and 32. The S sign from X also means A. If S is absent between the two copies, the cycle fails. Removing the second 8 would still leave the A projections SG and 8G. A fixed cycle cannot give G both predecessors. Removing the first 8 works and the proof supplies the cycles. Overlapping pairs turn 101 suggested unique cuts into just 23 sites across the three views.

## The 46 most constrained pairs

There is no exact match for Z13's eight distinct signs together with both Y requirements. Allowing nine or ten gives six Z408 pairs, 37 in Z340 reading order and three in Z340 print order. [Lean verifies the complete list](../src/Zodiac/Diagnosis/Coverage.lean). In all 46 cases, keeping Y or removing any one of its six repeated-sign positions [rules out common rotations](../src/Zodiac/Diagnosis/Exceptions.lean). This is stronger than the [earlier rejection](period-controls.md) with respect to period sizes, since there is no prescribed size. It concerns joint readings of a different set of fragments.

* For 42 pairs, [a repeated interval in X suffices](../src/Zodiac/Diagnosis/Robust.lean). The contradiction holds for any Y retaining the original signs, in any order and with any multiplicities. The values on all remaining signs are fixed by their readings.
* The three exceptions in Z408 use X starting at 113 and Y starting at 217, 218 or 219. Swapping the signs at source sites 221 and 232 works in all three. They are overlapping views of one exchange.
* For the printed Z340 pair at 53 and 179 no permutation of Y alone works. Dropping local Y7, then exchanging 8 and 17 in the shortened list, works.

[The exact classification](../src/Zodiac/Diagnosis/Exact.lean) proves necessity and provides [explicit permutations](../src/Zodiac/Diagnosis/Attained.lean). The broader question of histogram similarity has a different answer. Sort sign counts decreasingly and pad with zeros. Take half the sum of the absolute differences from the target counts, adding X and Y distances. Among all pairs sharing five signs, the nearest in each view are ten Z408 pairs at distance two and 28 and 20 Z340 pairs at distance one in reading and print order. These 58 pairs need not meet the shared singleton requirement. Two pass intact, both in Z408.

## Insert an actual extra copy

For each passing pair duplicate any sign of Y at every gap including the ends. Deduplicate identical damaged strings within the pair. For a sign occurring n times in 32 positions there are 33 − n distinct results. A change is visible if the damaged pair fails. Only visible changes are diagnosed. The original sequence is always one possible repair. A unique sequence can arise from several deletions within an equal run.

| Pair selection | Sign duplicated | Damaged strings | Visible | Unique original sequence | Unique position |
| --- | --- | ---: | ---: | ---: | ---: |
| All passing | Singleton | 6,023,776 | 4,157,418 | 416,228 | 290,596 |
| All passing | Repeated | 633,795 | 258,042 | 94,511 | 79,626 |
| Passing both Y requirements | Singleton | 277,888 | 184,732 | 24,136 | 18,449 |
| Passing both Y requirements | Repeated | 31,062 | 19,536 | 8,260 | 7,074 |

In the closest positive control with a duplicated singleton the original is uniquely recovered in 8.69% of trials. These are insertions into **32** signs. The proposed Z32 repair would leave 31. Also, the controls have a known key and no wording restriction. They measure the reliability of a rotation diagnosis in isolation. They cannot assign a probability to the proposed reading.

## Reproduction

[All window pairs](results/runs/diagnosis/controls.tsv) include both starts, the histogram distances, the letters with failed cycles, all passing cuts and insertion counts. Columns starting with one and more distinguish originally singleton and repeated signs. Choices sums the numbers of distinct repairs for the visible cases. The [optimized search](../src/attestation/diagnosis.hpp) uses successor and predecessor constraints. The [direct test](../tests/attestation/diagnosis.cpp) enumerates cyclic orders and constructs distinct damaged strings on short examples.

```sh
cmake --build build --target attestation_diagnosis test_attested_diagnosis
ctest --test-dir build -R '^attestation_diagnosis$' --output-on-failure
OMP_NUM_THREADS=5 nice -n 10 build/attestation_diagnosis research/results/runs/diagnosis
lake build Zodiac.Diagnosis.FalsePositive
```
