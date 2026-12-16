# What follows from the last two Z340 rows?

In the [Z340 solution report, Figure 41](https://arxiv.org/pdf/2403.17350#page=30), the ending is read as nine words. Six are reversed within their own boundaries. The [local extraction](../src/runs/flips.py) checks the last 34 indices against the recorded route and the corresponding decrypted signs against the solution. The [plan](flips-plan.md) asks whether that particular procedure explains Y = Z32 together with X = Z13. The July postscript motivates the trial ending ALONG THE RADIANS. It does not specify the plaintext.

## A short impossibility proof

Keep the 17-letter opening and the 15-letter ending in their respective rows. Reverse each word independently. The last seven letters can be RADIANS or SNAIDAR. On the page, the second copies of C and 9 sit at the first and last letters of this word. Their first copies start the top row. Hence the opening has to start **RS or SR**. Check the possible first tokens, also allowing their reversals. None supplies that prefix. Even a single-letter or single-digit initial token cannot help because its first character already fails.

[Lean](../src/Zodiac/Flips/Individual.lean) proves this for any continuation of the initial token, under deterministic substitution. It uses only the C and 9 pairs. Neither X, the O pair nor a rotation hypothesis enters.

There is a separate obstruction when the exact 34-position reading order is projected onto 32 physical cells. Remove any two cells, close the gaps and read in the inherited order. The last sign is always 9. Therefore its first occurrence has to read S. For this family of openings the second and third letters cannot be S. If 9 is at the very start instead, C is second and at position 21. That forces the prefix SN, also excluded. [Lean proves this across all 561 choices](../src/Zodiac/Flips/Physical.lean), including the alternative RADIANS AND ? INCHES with any character in place of the question mark.

## Relax the tests

The [opening family](last-row.md) plus that alternative gives 79,023 input forms. A repair in the table changes either member of one disagreeing pair to the other letter. This narrower test counts repairs of sign equalities. The [two-term search](transfer.md) allows a wider edit model.

| Applied order | Exact histories | Histories with one conflicting pair | Distinct repaired Y keys |
| --- | ---: | ---: | ---: |
| 34-cell pattern, lower row left aligned | 0 | 584 | 1,168 |
| Centered | 0 | 876 | 1,752 |
| Right aligned | 0 | 182 | 364 |
| All 42 distinct physical orders | 0 | 11,642 | 23,284 |
| Word flags aligned at start | 0 | 51 | 69 |
| Word flags aligned at end | 0 | 6 | 12 |

None of these repairs passes complete rotations on Y, whether checked in reading or printed order. The 42-order total includes the three designated alignments. It counts each distinct order once. [Physical orders](results/runs/flips/physical/physical.tsv) · [Physical keys](results/runs/flips/physical/unique.tsv) · [Word flags](results/runs/flips/preset/unique.tsv)

Allowing both whole rows to reverse independently as well as each word gives 14,103,616 histories for each of four row orientations. Only reversing the lower row while keeping the upper one forward produces exact hits. There are 536 histories for 38 distinct source openings. Of these, 360 give alphabetic values at all five shared signs. No exact history passes complete Y rotations. Among the one-conflict repairs 13,448 histories allow rotations in printed Y. None also passes the printed joint test with alphabetic shared values. [Full counts](results/runs/flips/free/counts.tsv) · [Distinct results](results/runs/flips/free/unique.tsv)

The distinction matters because the two solved messages contain departures from perfect cycles. These negative results under strict rotations are diagnostics. The two short impossibility proofs apply even with no rotation requirement.

Run `python3 -B src/runs/flips.py data research/results/runs/flips/physical physical`. Substitute `preset` or `free` in both places for the remaining searches.
