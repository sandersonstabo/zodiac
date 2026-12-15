# What a nearly spelled match can prove

**One unrelated passage has exactly one joint repair and word placement.** The three words “coffee or other” appear in a list of provisions in [Grant's memoirs](https://www.gutenberg.org/files/5864/5864-h/5864-h.htm#:~:text=coffee%20or%20other%20small%20rations). They are at letter 321,543 of document 441 in our [normalized PG-19 shard](reversal.md#reproduction). This is an example selected after the search to demonstrate ambiguity.

1. Reverse COFFEE, leaving OR and OTHER forward.
2. Change H to F, giving `EEFFOCOROTFER`.
3. In the joined 32 signs put RADIANS at 10 and INCHES at 23, counting from one.

The [Lean statement](../src/Zodiac/Spelling/Example.lean) permits either direction for each source word, zero or one substitution and all 1,680 nonoverlapping placements, orders and orientations of the two units. It requires one common sign cycle per letter in printed sign order, with fresh starting points. The [proof of uniqueness](../src/Zodiac/Spelling/Unique.lean) leaves exactly this reading and placement. It neither assumes nor proves that the book passage was intended.

Even after fixing those letters, Lean counts [139,793,288,198,256,000 distinct Z32 strings](multiplicity.md) that can finish the job. They include gibberish. These two theorems can both be true because one counts the solutions to a narrow clue search, while the other counts what remains to be read.

## Does a repair distinguish the signs?

The [plan](word-edits-plan.md) fixed one primary comparison. Use 13-letter passages comprising two or more complete tokens, permit whole-word reversals and one replacement, and require the two unit words in ordinary directions under the shared cycle. Of 18,893,491 book occurrences **25** fit, from 24 different sources, with 32 different repaired readings. **613 of 1,024 sign orders** including the original did at least as well. The earlier [exact comparison](reversal.md) found no such occurrence.

The table gives numbers of source occurrences, counting each at most once per column. Directions refer to the source words. Both unit words must run forward in the last four columns. The rank counts all sign orders with at least the observed number of matches when any source words may be reversed. The real order has index 0 in the saved files.

| Source letters and allowed edit | Windows | Plain key, any turns | Shared cycle, any turns | Direct with units | ≤1 turn with units | Any turns with units | Rank of any turns |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [12, insert](results/word-edits/books-12-orders.tsv) | 18,774,332 | 12,792 | 7,867 | 1 | 2 | 15 | 719 |
| [13, replace or retain](results/word-edits/books-13-orders.tsv) | 18,893,491 | 11,619 | 7,110 | 1 | 7 | 25 | 613 |
| [14, delete](results/word-edits/books-14-orders.tsv) | 18,964,207 | 1,354 | 494 | 0 | 0 | 0 | 1,024 |

Allowing either unit word to run backward adds two 12-letter occurrences. The other five collections together contribute one 12-letter occurrence in Brown. The [full table](results/word-edits/table.tsv) includes all subsets and baselines. Counts reflect the corpus, its normalization and the rules chosen. They are neither independent trials nor probabilities of authorship.

There is an instructive failure in the sole direct 12-letter book match. Document 713, letter 42,688, reads `FROM TH TO TH OF` in the token file. [The original passage](https://archive.lib.msu.edu/DMC/digital.lib.msu.edu/collections/applied/catechismsteam/AOM-2.pdf#page=22) gives two fractions. Stripping digits leaves the ordinal suffixes. The computer found a legal edit to a piece of text that no one wrote that way.

## Restricting the edits

Restricting repairs to the [observed directed differences](../data/solutions/edits.tsv) leaves 1,919 plain, 1,061 rotating and one joint match in the 13-letter book test. For the latter, 434 orders do at least as well. The source in document 421, letter 467,659, reads `AS USUAL FULL OF`. Turn the first two words and change S to O to obtain `OALAUSUFULLOF`. The same direction of substitution occurs in the archived BRINGS to BRINGO alignment. Thirteen normal placements work, or 55 with reversals. The two other lengths give zero joint matches after that restriction.

A spelling substitution here changes the proposed source before encryption. A sign error changes the recorded sign and can alter which steps of a cycle are observed. The [sign-error analysis](sign-errors.md) treats the latter question. Neither experiment identifies the cause of differences in the solved ciphers.

## Checks and reproduction

Use the [same inputs](reversal.md#reproduction) and a release build. The [search](../src/reversal/spelling.cpp) filters candidates with [three disjoint equality pairs](../src/Zodiac/Spelling/Pairs.lean), checks the remaining constraints and restores the missing position. [Completion](../src/Zodiac/Spelling/Completion.lean) gives the precise edit rules. Run from the project root.

```sh
out=build/outputs/word-edits
mkdir -p "$out"
OMP_NUM_THREADS=3 build/word_edits build/inputs "$out" all solved early later historical brown books > "$out/table.tsv"
```

A second build without OpenMP or native CPU flags reproduced all 37 outputs byte for byte. The [brute-force test](../tests/reversal/edits.cpp) checks the edit index on short cases. The 13-letter plain counts agree with the previous search. A separate calculation checked every saved real-order joint edit and tested all 1,680 placements for each of 48 different repaired texts across collections and lengths. There are 60 edit records, including different ways to reach the same result. The saved aggregate and order tables omit the raw passage lists.
