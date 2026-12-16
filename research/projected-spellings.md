# What allowing a spelling error actually buys

**Allowing one letter change is important. Broadening that to one edit of any kind adds very little here.** This result concerns the set of short readings with at least one completion. The full long readings can vary enormously even when the set of short readings barely moves.

Start from [the literal-word test](projection.md). Change at most one of the two unit terms in Y. A change can replace, remove or insert one letter, or transpose two adjacent letters within a word. Keep the remaining term literal. Keep the reading order and the same disjoint-placement, sign, inventory and cycling conditions. Put no restriction on numbers for this calculation.

## Exact counts

| Inventory | Links | Both literal | Up to one substitution | Further readings from other edits | Up to one edit |
|---|---:|---:|---:|---:|---:|
| Actual | 5 | 88,058,880 | 186,563,474 | 20,510 | 186,583,984 |
| Actual | 6 | 33,022,080 | 71,553,412 | 2,272 | 71,555,684 |
| Floor | 5 | 410,235,840 | 768,936,460 | 2,356 | 768,938,816 |
| Floor | 6 | 117,210,240 | 230,999,834 | 152 | 230,999,986 |

These are counts of distinct 13-letter readings, with overlap removed. The [Lean proof of the totals](../src/Zodiac/Census/Totals.lean) starts with the actual cipher definitions. It counts sign assignments algebraically. An independent [C++ calculation](../src/emission/domain.cpp) visits the short assignments against sets derived from possible Y completions. The totals match in all four settings. The rules were inferred after inspecting those search results. The proof answers whether the match must hold under the model. This is not a prospective test of the model.

## How a spelling can matter

Only four of the thirteen positions in the two words can enable a new X by a substitution. They are **D** in RA**D**IANS and **N**, **C** and **H** in I**NCH**ES. In every setting each of the four can add readings on its own. But every X gained by changing N can instead be obtained by changing C, possibly with another Y. Hence three substitution sites suffice to cover the whole union, including every literal reading. See the [four-site theorem](../src/Zodiac/Projection/Witnesses.lean), [crossings](../src/Zodiac/Projection/Crossings.lean), [containment proof](../src/Zodiac/Amend/Three.lean) and [exact rule](../src/Zodiac/Amend/Summary.lean).

For five links with actual inventories, the 343,224 additional X readings for the N change require `C` at X8 and X13, `I` at X10 and no `H`. The altered word starts at Y8. As the two linked signs appear in reverse order there, the initial I can coincide with X10 and the surviving C with X8. There are further conditions on unused letters and D in the [precise statement](../src/Zodiac/Amend/Statements.lean). This says where an exception is possible. A changed N need not have been intended.

There are just two ways to gain further X readings after all substitutions. Both omit a letter of INCHES. The [Lean reduction](../src/Zodiac/Omission/Reduction.lean) establishes the following facts for arbitrary candidate letters, regardless of whether they form words.

* **INHES can start at Y15 with RADIANS at Y20.** In this group X starts with S, contains C and lacks H and O. The S ending RADIANS is the linked Y26. All four letters CGMV must occur in X. Giving all missing letters one sign would require nine distinct singletons on eight signs. This group therefore disappears in the floor experiment.
* **INHES or INCES can start at Y27 with RADIANS at Y15.** In this group X starts with LINH, OINH, LINC or OINC, contains both C and H, and reads E at positions 5, 7 and 9. With six linked positions X6 must read S. The same is true with five when X4 reads C. This second family works in all four settings.

These are sufficient placements covering the new readings. They need not be the only placements. Neither the omission nor a repeated substring constitutes independent evidence of the proposed key.

| Inventory | Links | S group | Final group with H at X4 | Final group with C at X4 |
|---|---:|---:|---:|---:|
| Actual | 5 | 19,194 | 1,260 | 56 |
| Actual | 6 | 2,160 | 56 | 56 |
| Floor | 5 | 0 | 2,280 | 76 |
| Floor | 6 | 0 | 76 | 76 |

The first count nearly came out six too high. Those six arrangements already work by altering H. They have the same letters everywhere except for the six permutations of GMV on K, M and the hook. See [the overlap deduction](../src/Zodiac/Census/Cuts.lean) and [the disjoint count](../src/Zodiac/Census/Singletons.lean).

## Hand check for the actual five-link case

Partition X by the occurrence of C and H. With neither, the count is exactly the INCHES-only total. With at least one present, D must be absent from the three doubled signs.

| Occurrence in X | Calculation for literal or substituted terms | Count |
|---|---|---:|
| Neither | [Literal INCHES](projection.md) | 113,218,560 |
| H only | [Direct count](../src/Zodiac/Census/Single.lean) | 36,691,200 |
| C only | 36,691,200 less 134,226 failures | 36,556,974 |
| Both | 79,380 + 7,560 + 9,800 | 96,740 |
| Total | All four disjoint rows | 186,563,474 |

To reproduce the C-only deduction, first count the readings with CGMV present and L in the first six sign values in the order `AN0KEzM[`. There are 137,088. Remove 2,592 readings with O on M or the hook. Of the remainder, 240 are covered by an early C change, 30 by a late H change, with zero overlap. This leaves 134,226 failures. The [counting lemma](../src/Zodiac/Census/Boxes.lean) checks when the number of previously used choices in each column is independent of their particular values. [Required letters](../src/Zodiac/Census/Demands.lean) are counted by subtraction. The [paired cases](../src/Zodiac/Census/Together.lean) use the distinctness of the eight assignments to rule out double counting.

## Weight of real and plausible spelling

The percentages use the total X language weight over the 222,066,432 compatible short readings, before adding terms. Count each X once. The six character models use Brown or books plus the earlier author material. The 5-after stress test adjusts the opening to favor words that follow a standalone IS. The last column uses parts per million of the same denominator. Tiny differences here are floating-point measurements.

| Model | Literal | Up to one substitution | Added by remaining edits, ppm |
|---|---:|---:|---:|
| Books 3 | 22.04% | 87.97% | 14.84 |
| Books 5 | 15.39% | 80.50% | 0.89 |
| Books 5 after IS | 16.18% | 79.23% | 0.11 |
| Brown 3 | 22.48% | 87.01% | 11.04 |
| Brown 5 | 17.62% | 82.81% | 0.45 |
| Brown 5 after IS | 19.71% | 79.41% | 0.04 |

The [passage check](results/runs/projected/passages.tsv) gives a more concrete reason to keep imperfect spelling. There were 31 exact book windows for X with five links and the original inventories, representing nine different strings. All contained H. Changing H in INCHES permits 27 of those windows, including eleven occurrences of `ONTHEDEFEATOF`. The other four, including `OFTHERECENTOC`, contain C as well. None is supported by any single unit edit. A locally fluent result in an unrelated book is a warning about false positives.

This experiment allows any substitution letter at any one site. It does not estimate how often the writer would actually produce such a spelling. Dropping a letter inside a proposed term and changing the value of a printed sign at one occurrence are different hypotheses.

## Reproduction and scope

The [placement tables](results/runs/units/) feed [the projection code](../src/runs/projected.py). Each surviving placement supplies sets of allowed letters for the eight X signs. Keep the global requirement of eight distinct choices. Remove contained sets for the same event and combine the remaining sets in a transition table. The [paired checks](../src/runs/coverage.py) recover completions and compare totals and leading readings with the direct projection calculation.

Read the [coverage table](results/runs/projected/coverage.tsv) by model, inventory and width. The `new_readings` column is measured against literal units in each row. Subtract `literalOrSubstitution` from `unitUnion` for the additional counts in this report. `blockUnion` also asks for numbers and tests a separate question. In the [partition table](results/runs/projected/partitions.tsv), [event indices](results/runs/projected/labels.tsv) are bit positions. The conflict values 1, 2 and 4 mean C present, H present and D on a doubled sign. Combinations add. [Example pairs](results/runs/projected/examples.tsv) show the uncorrected readings and one completion per recorded case.
