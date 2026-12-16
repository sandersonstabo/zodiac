# Covering Z13 with 22 placements of the two unit words

[Lean proves](../src/Zodiac/Panel/Total.lean) that **23,023,311,208 different uppercase readings of Z13** are possible when a compatible Z32 includes both literal words. For a yes-or-no test on Z13, **22 placements suffice and no 21 can do it**. Even that smallest selection can be made 172,800 different ways. Eleven placements cannot be dropped however large the search.

These exact results extend the [four-placement result](interior.md) to all placements. They use the two [printed texts](../data/sources.md), one value per sign, and a cyclic list of distinct signs for each plaintext letter. Each letter can start at a different point of its list in each message. All three circles in Z13 are the same sign. The [July postscript](https://www.zodiackiller.com/LL5HR.html) suggests the subject of Z32. Treating RADIANS and INCHES as literal strings is an additional assumption. In particular, either word can cross the line break, with no overlap, in either order. No spelling repair or sign change is permitted in this calculation.

## A small search with exactly the same short readings

A placement is a pair of one-based starts in Z32, with RADIANS given first even when it comes later in the text. Some of the 420 possible pairs cannot be completed. Some permit exactly the same short readings as others, and some permit fewer. The table describes **every** complete selection of size 22. Take one option per row. An interval includes both endpoints. The last row represents eleven separate decisions with one choice each.

| RADIANS | INCHES | Choices |
|---:|---:|---:|
| 17–19 | 11 | 3 |
| 14 | 21 | 1 |
| 15–20 | 27 | 6 |
| 15–19 | 26 | 5 |
| 15–18 | 25 | 4 |
| 15–19 | 7 | 5 |
| 15–17 | 24 | 3 |
| 10 | 17–20 | 4 |
| 15–16 | 23 | 2 |
| 12 | 19–20 | 2 |
| 18–19 | 12 | 2 |
| (23,3), (21,3), (24,8), (23,4), (10,23), (10,24), (21,4), (22,8), (10,25), (10,26), (10,27) | Pairs as written | 1 each |

Multiplying the option counts gives 172,800. Order within the selection is irrelevant. The two words' positions in a complete Z32 still matter. A reduced selection will, in general, lose distinct Z32 strings, change the total number of keys and misrepresent the frequency of placements. Use it only to decide which Z13 readings have some completion.

[Coverage](../src/Zodiac/Covering/Transfer.lean) follows by testing each placement against the 18 possible maximal sign groups from the [catalog](../src/Zodiac/Catalog/Statements.lean), or by applying the four-placement rule. For the lower bound [22 examples](../src/Zodiac/Covering/Examples.lean) have disjoint sets of permitted placements. No placement serves two of the examples. This proves [minimality](../src/Zodiac/Covering/Minimum.lean) without presuming anything about English. A second collection of 22 examples narrows the options in a minimum selection. The [family](../src/Zodiac/Choices/Family.lean) and [count](../src/Zodiac/Choices/Census.lean) proofs establish both directions of the table and the number of distinct selections.

### What happens if the search can be larger?

The last eleven pairs are [unavoidable](../src/Zodiac/Choices/Essential.lean). Each has at least one short reading with no alternative. Pair (14,21) is necessary in every minimum selection, yet [two additional placements](../src/Zodiac/Choices/Escape.lean) allow a 23-pair selection without it. Keep the other 21 first choices. Add (1,13) and (15,2).

Why two? First look at the values of the three Z13 signs E, z and K. If the three values miss D, H or C, a retained placement already works. Otherwise they must be D, H and C in some order. When the hook maps to D, (15,2) works. For all other hook values, (1,13) works. The 22-pair result rules out replacing the omitted pair with just one other.

## Counting each short reading once

The [19 rows of letter choices](../src/Zodiac/Panel/Statements.lean) form a direct test on the eight distinct Z13 signs. Read the letters as case-sensitive sign labels in the constraints below. Equality means two signs decode to the same plaintext letter.

1. The circle 0 must differ from all seven other signs. A and E must each differ from N. E, z and K must each differ from M.
2. If the hook equals N, then neither M nor z can equal N.
3. At least one row must allow all eight values. The circle has the same 17 choices in every row, the letters outside RADINSCHE.

[Local](../src/Zodiac/Panel/Local.lean) proves the first two tests characterize the permissible short sign groups. [Filter](../src/Zodiac/Panel/Filter.lean) proves the conjunction of all three tests is equivalent to the existence of a complete pair with the two literal words. A row allowing each sign individually would generally leave joint restrictions unchecked. [Check](../src/Zodiac/Panel/Check.lean) verifies joint sufficiency for these particular rows.

| Rows | Short readings | Accounting |
|---|---:|---|
| Repeated signs A, N, 0, M all outside the nine unit letters | 21,589,303,680 | Four placements suffice |
| RADIANS at 10 and INCHES at 17 | 1,343,438,464 | M is R, so there is no overlap with the first row |
| Seventeen more rows | 1,199,003,336 | Mutually exclusive |
| Already counted in the first two | −1,108,434,272 | Subtract once |
| **Total** | **23,023,311,208** | **90,569,064 require the last seventeen rows** |

[Swap](../src/Zodiac/Panel/Swap.lean) proves that interchanging the circle value and B preserves each row. Fix the circle to B, then multiply the count by 17. For each allowed N and M, the remaining five choices factor into A, E, K and the pair consisting of z and the hook. [Measure](../src/Zodiac/Panel/Measure.lean) and [Words](../src/Zodiac/Panel/Words.lean) give that product and the exceptional pair exclusions. [Overlap](../src/Zodiac/Panel/Overlap.lean) sums the disjoint rows and removes intersections. The resulting proportion of 99.6066% in the first two rows is for equal weights on distinct short texts. It is sensitive to [weighting by language](short-words.md).

An independent enumeration in [Python](../src/short/support.py) uses 230 partitions of the eight signs, assigns the nine named letters, and counts the other 17 by falling factorials. It finds [391 different sets of possible placements](results/short/classes.tsv), each accompanied by a short example. The eleven singleton sets contain 9,575,352 readings in total. The separate [C++ counts](results/short/population.tsv) agree on the union and each of the 119 nonempty placements. The 391-set breakdown is computational.
