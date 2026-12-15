# Does the end of Z340 help with the short ciphers?

The [Z340 solution, Figure 41](https://arxiv.org/pdf/2403.17350#page=30) gives six backward words among its final 34 printed positions. Two tests follow the [plan](reversal-plan.md). Copying those exact positions leaves no close historical pair, while reversing individual words increases the matches roughly as often on artificial patterns. There is little to recommend a particular reversal.

## Copying the reading order

Take printed cells 307 to 340. Remove the six cells from elsewhere read among them, preserving the relative order of the remaining cells in the [published route](../data/solutions/z340-route.tsv). Restrict to a contiguous interval of 13 or 32 printed cells and rebase the indices again. There are 22 and 3 possible starts. The [Lean statements](../src/Zodiac/Reversal/Statements.lean) use zero-based offsets in the template. The tables here use one-based starts, with zero denoting the original order.

[Historical proposals](results/reversal/history.tsv) use 4,831 distinct literal 13-letter strings and the four 32-letter texts in the [earlier comparison](historical-screen.md). Each different letter observed at a repeated or shared sign costs one for every occurrence that must change under the best common assignment. The entries below include every combination of starts. The 12- and 14-letter proposals in the wider pool add no pairs within two changes.

| Short order | Long order | Pairs tested | Exact | One change | Two changes |
|---|---|---:|---:|---:|---:|
| Original | Original | 19,324 | 0 | 3 | 53 |
| Copied | Original | 425,128 | 0 | 0 | 0 |
| Original | Copied | 57,972 | 0 | 0 | 29 |
| Copied | Copied | 1,275,384 | 0 | 0 | 0 |

All four long proposals and 4,705 of the short ones already fit their printed repetitions individually. The comparison therefore favors the original order. None of the 22 copied orders gets the historical ALFRED E NEUMAN proposal within two changes even on Z13 alone. Its original cost is one. For all three long starts, positions 6 and 14 must still agree. Lean proves these costs and the surviving equality under the stated order. It also gives the exact conditions for a shared key on both routes.

Requiring [both unit words and rotation](units.md) gives 17.85% of the eligible short strings on the original order, 17.58% with both first copies, and 16.23% to 18.92% over all 66 copies. [Full counts](results/reversal/units.tsv) include the eligible population for each route. Changes in the order affect that denominator.

## Letting the two unit words run backward

Keep the printed sign order for cycles. Move both words, exploring both orders and either direction for each word. The [table](results/reversal/repeated.tsv) counts each distinct Z13 reading once. Each direction column uses 1 for RADIANS first, 2 for INCHES first, 3 for both orders, 0 for neither. The four columns are the consecutive two-bit fields of the mask, least significant first. A backward RADIANS still counts as the RADIANS word. The active signs are those among the four repeated Z13 signs that decode to one of the nine distinct unit letters.

| Directions supported, in either order | Z13 readings |
|---|---:|
| Neither word reversed | 23,023,311,208 |
| RADIANS only reversed | 21,905,716,792 |
| INCHES only reversed | 22,959,542,984 |
| Both reversed | 21,824,612,750 |
| Any of the four | 23,258,619,462 |
| All four | 21,613,152,640 |

The first four rows overlap. Allowing word reversals adds 235,308,254 readings, an increase from 17.85% to 18.03% of 128,970,316,800. Of the surviving readings, 92.93% allow every direction combination. None assigns the circled sign to a letter in either word. A [Lean result](interior.md) explains why the enormous class avoiding all nine letters on the repeated short signs never needs a reversal.

## Complete words in Z13

Use every [multiword occurrence](results/reversal/windows.tsv) with exactly 13 letters. Reversing whole words respects their boundaries. Only nonpalindromes add choices. Count a source occurrence once at the smallest number of reversals that works. Ordinarily a sign can have only one value. The final column permits one substitution in the source text. A match there need not admit rotation.

| Source | Windows | Direct | At most one reversal | Any reversals | Any, within one substitution |
|---|---:|---:|---:|---:|---:|
| [Solved](results/reversal/orders-solved.tsv) | 58 | 0 | 0 | 0 | 0 |
| [1969 letters](results/reversal/orders-early.tsv) | 483 | 0 | 0 | 0 | 0 |
| [Later letters](results/reversal/orders-later.tsv) | 239 | 0 | 0 | 0 | 0 |
| [Historical books and articles](results/reversal/orders-historical.tsv) | 59,393 | 0 | 0 | 2 | 49 |
| [Brown](results/reversal/orders-brown.tsv) | 210,442 | 1 | 1 | 1 | 126 |
| [PG-19 shard](results/reversal/orders-books.tsv) | 18,893,491 | 75 | 130 | 176 | 11,619 |

The historical occurrences are one repeated musical refrain. The 176 PG-19 occurrences represent 75 distinct spaced sources and 80 distinct 13-letter arrangements. A source can admit multiple arrangements. The two smaller same-writer samples and the solved ciphers are too small to give a strong negative inference.

For a full reference distribution under plain substitution, place the triply used sign in three cells, pick six of the remaining ten and match these into three unlabeled pairs. Leave the last four single. [Lean](../src/Zodiac/Profiles/Count.lean) counts these patterns without duplication. The C++ code indexes them by their three pairs and then by the triple in the seven remaining cells. Count ties as equal or better than the actual result.

| Source | Direct rank | At most one reversal | All reversals | Improvement over direct |
|---|---:|---:|---:|---:|
| Brown | 83,147 | 270,097 | 485,365 | 900,900 |
| PG-19 | 78,179 | 149,639 | 295,444 | 372,523 |

All ranks are out of 900,900 including the original. In PG-19, 41.35% of the patterns gain at least 101 occurrences. The increased count does little to single out Z13.

For constraints that depend on the identities of the signs, use the observed order plus 1,023 fixed shuffles. The 176 PG-19 occurrences fall to 48 when a shared rotating key has to extend to all Z32 signs. A total of 229 orders reach at least 48. Requiring both unit words anywhere, even reversed, leaves zero. Just 158 of the 1,024 orders admit any hits under these added requirements. In Brown, four orders admit hits, including none on the observed order. The final zero is unexceptional.

## Recovering known directions

The [controls](results/reversal/controls.tsv) include all three complete 13-letter windows in the last 34 positions of Z340. The published key recovers their printed letters. An independent enumeration includes the correct arrangement exactly once in each trial. The number of arrangements fitting the observed repetitions is 8 of 32, 8 of 8 and 4 of 4. The last two fragments have no repeated signs.

For a broader check, restore the 58 solved windows to reading order and reverse one whole word of length two, three, four or eight wherever possible, matching the lengths in the final block. Ignore palindromes. There are 76 trials in Z340 and 74 in Z408. Just seven trials recover only the correct directions, all in Z340. Allowing a single letter mismatch leaves every trial ambiguous. These are overlapping descriptive controls. More repeats in Z13 can still provide greater discrimination.

## Reproduction

Use the [historical](historical-screen.md), [passage](passages.md) and [Brown](validation.md) files. For the [first PG-19 shard](groups.md#reproduction), take each text as UTF-8 bytes in file order. Uppercase ASCII, remove ASCII apostrophes and hyphens immediately between letters, join all maximal A–Z runs with single spaces, then append LF per book. Save as `build/inputs/general-words.txt`, SHA-256 `436ec85b45ff36f2dae0f72a7c56da33c3e14f693fec18a1a6bc0ce20a829b81`. Removing spaces exactly reproduces the 370,290,257-byte normalized corpus.

```sh
out=build/outputs/reversal
mkdir -p "$out"
build/reversal history build/inputs > "$out/history.tsv"
build/reversal units > "$out/units.tsv"
build/reversal directions > "$out/repeated.tsv"
build/orientations build/inputs > "$out/controls.tsv"
OMP_NUM_THREADS=3 build/orientations build/inputs "$out" solved early later historical brown books > "$out/windows.tsv"
```

The [direction tests](../tests/reversal/directions.cpp) compare reduced alphabets with all key assignments and explicit cycle permutations. The [order tests](../tests/reversal/orders.cpp) compare the indexed search with a direct scan of the 1,024 sample orders. A single thread without native optimizations reproduced all seven window tables byte for byte. The [Lean results](proofs.md) check specific mathematical claims. They do not formally verify the corpus, historical attribution or C++ loops.
