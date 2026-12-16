# What the proofs establish

All proofs here concern explicit models and the [local transcription](../data/sources.md). None infers the writer's method from the existence of a key. The [direct substitution theorem](../src/Zodiac/Direct.lean) proves that the five short equalities, three long equalities and five shared equalities are jointly necessary and sufficient. They leave 32 freely chosen values. The [ending proof](../src/Zodiac/Ending.lean) establishes the exact cost of the proposed short string ALFREDENEUMAN. One letter must change in isolation and three must change with an imposed INCHES ending. The cost counts discrepancies wherever they occur. It says nothing about who wrote the letters.

## How many more letters does Z32 need?

The [rotation assumption](../src/Zodiac/Rotation/Statements.lean) gives each plaintext letter a cyclic list of distinct signs. Its occurrences in each message must follow this list, with an independent starting point per letter and message. Use the original printed orders and one common sign for all three circles. Different signs can mean the same letter. A grouping records all the signs assigned each letter, omitting the letter names.

[ExtensionCriterion](../src/Zodiac/Rotation/Extension.lean) proves that the [two conflicts](rotations.md) involving N and the hook are exactly what Z32 adds to an otherwise valid Z13 grouping over 26 letters. [ExactCost](../src/Zodiac/Alphabet/Cost.lean) then gives the minimum number of **new plaintext letters**, absent from Z13, that any completion must use.

Start at three. Subtract one if the hook has its own group in Z13. Subtract one more if at least one of these holds.

- E has its own group.
- The crosshair, transcribed as z, has its own group.
- K has its own group.
- The group containing K consists of K and the hook alone.

Apply the second subtraction only once, even if several conditions hold. These are tests of cipher signs. For example, E does not have to represent the letter E.

### Why this is a minimum

The projected signs C and O cannot share a value. Their combined sequence is COOC, which cannot alternate. Each can use an old letter only if it belongs to a solitary hook. Both must differ from each of the late signs L and W. At least one of L and W can use only a new letter, a solitary hook or a group in the list above. The exception allowing W to join a group consisting of E and the crosshair rules out L joining that same group. See the [finite certificate](../src/Zodiac/Alphabet/Restriction.lean) and [lower bound](../src/Zodiac/Alphabet/Lower.lean).

The [constructions](../src/Zodiac/Alphabet/Construction.lean) attain the bound. For example, with a solitary hook and a solitary E, group the two repeated signs C and 9 with the hook. The Z32 projection reads C9[C9, a fragment of a three-sign rotation. Use one new letter for O. The other private signs, each used once, can go to E in their Z32 order. In the special K and hook case, the last three private singletons L, P and W go with that pair. The earlier private singletons fit between the two C9 pairs. These extreme completions illustrate the mathematics. They have no claim to be English.

### Census

[Enumeration](../src/Zodiac/Inventory/Patterns.lean) takes the first remaining sign, tries every permissible set of companions, then repeats on the remaining signs. Lean proves coverage for any key, verifies a representative key for every entry and checks absence of duplicate patterns. The [census](../src/Zodiac/Inventory/Census.lean) partitions the 230 surviving groupings by their exact costs. Twenty-five of the 255 Z13 groupings fail the extension test.

| Letters in Z13 | One new | Two new | Three new | Groupings |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 0 | 0 | 1 | 1 |
| 4 | 0 | 6 | 29 | 35 |
| 5 | 4 | 67 | 33 | 104 |
| 6 | 19 | 52 | 2 | 73 |
| 7 | 10 | 6 | 0 | 16 |
| 8 | 1 | 0 | 0 | 1 |
| Total | 34 | 131 | 65 | 230 |

[Capacity](../src/Zodiac/Inventory/Capacity.lean) proves that for any finite alphabet there is exactly one further test. Add the cost to the number of distinct Z13 values and check whether the sum fits the alphabet. Nine letters suffice for every surviving grouping. The eight-singleton case requires all nine. Six letters are both sufficient for some key and necessary for every key. The six signs A, N, 0, C, O and W must take different values.

The table counts equality patterns. A pattern that uses more plaintext letters has more ways to choose their names. A share of this table is therefore neither a fraction of named keys nor a probability of a reading.

## Spelling and sign errors in Z408

The [cycle study](lapses.md) gives all seven minimum-error decisions for the first 272 signs and proves the six affected sign orders unique. The [penalty statements](../src/Zodiac/Lapses/Penalty.lean) classify all optima for every positive rational price of a changed position. The [prediction statement](../src/Zodiac/Lapses/Prediction.lean) specifies four scheduled signs common to all seven fits.

## Correcting printed signs in Z13 and Z32

The [joint sign-error study](sign-errors.md) proves the sharp minimum for the mascot proposal with both unit words. [CompletePatterns](../src/Zodiac/Misprint/Patterns.lean) classifies all 208 choices of placement and changed sites. [ExactLetters and CommonLetters](../src/Zodiac/Misprint/Implications.lean) state what must be readable for a given placement and across all placements. The internal numbering is 1 through 13 for Z13 and 14 through 45 for Z32. Subtract 13 for positions in the long message.

## Counting sign errors for an arbitrary pair of texts

The [slot statements](../src/Zodiac/Slots/Statements.lean) apply outside the Zodiac data as well. A slot is a letter together with its place in that letter's cycle. The two messages can begin at different places in each cycle.

[Bounded](../src/Zodiac/Slots/Period.lean) removes every sign unused by either of the two excerpts for a letter. [PeriodLimit](../src/Zodiac/Slots/Phase.lean) then gives both directions of a finite test. When at least one excerpt contains the letter, try periods from one through the sum of its two occurrence counts. Start the first excerpt at zero and try offsets in the second excerpt below the period. The pair ABC and CDA needs a cycle of length four even though each excerpt has length three.

[SignBudget](../src/Zodiac/Slots/Matching.lean) assumes the slots have been chosen. It equates a feasible correction budget with omitting at most that many positions so that, among the remaining positions, two slots agree exactly when the observed signs agree. Each unmatched slot may use a distinct new symbol. The proof constructs that extension and proves injectivity. CrossLetter proves that when the same sign is claimed by two different letters, at least one of those two assignments must be entirely relinquished. SingleNewSign and PatternCost justify using one representative of the unseen signs for a single replacement.

These are reductions behind the [computations](misprints.md). They do not establish the C++ implementation, the Hungarian algorithm or the historical accuracy of perfect cycling.

## Counting distinct texts

The [completion study](completion.md) proves the exact number of complete uppercase Z32 readings at the four-sign minimum, with and without YOU AND at 6–11. It covers both the observed sign inventory and an enlarged inventory. [Total and AddedPhrase](../src/Zodiac/Counting/Statements.lean) use a duplicate-free list definition of cardinality. [PairCriterion, SpanCriterion and KeyCriterion](../src/Zodiac/Alternation/Statements.lean) apply to any single message. They characterize the cycle assumption by forbidden pairs of signs.

## Substitution costs and old columns

[Agreement](../src/Zodiac/Agreement/Statements.lean) proves optimality for arbitrary finite observations, including ties. [Columns](../src/Zodiac/Columns/Statements.lean) tests the shared seats against Z408 and proves both attainable word-placement bounds. [Tail](../src/Zodiac/Tail/Statements.lean) covers the 1,080 rearrangements of signs within the same plaintext letter and tests all six Z13 alignments. See the [column study](columns.md) for assumptions, controls and separate measurements.

## Movable unit words

[Placement](../src/Zodiac/Placement/Statements.lean) proves both exact counts of universally available positions and the resulting extension of every Z13 key under ordinary substitution. The [postscript study](clues.md) gives the distinction between movable and fixed words.

[Partial assignments](../src/Zodiac/Partial/Statements.lean) characterize when a consistent distinct-sign assignment covering the short cipher with at most 23 bindings extends to a complete rotating key. Deleting up to k observations is equivalent to matching a subsequence of the required length, even if the observations repeat. [Costs](../src/Zodiac/Placement/Costs.lean) specifies 14 readings. [Leaders](../src/Zodiac/Placement/Leaders.lean) proves the exact minimum number of unit-letter errors in each direction by combining lower bounds with constructive witnesses. The [unit study](units.md) separates those proofs from counts over the entire candidate space.

[Four placements](interior.md) give an exact test when the repeated Z13 signs avoid the unit letters. [Classification](../src/Zodiac/Interior/Classification.lean) proves that there are twelve minimum covers up to order. They share one compulsory placement. [Census](../src/Zodiac/Interior/Census.lean) counts the resulting union of distinct short readings.

## Reversing words

[Reversal](../src/Zodiac/Reversal/Statements.lean) extracts the 34 final positions from the saved Z340 order. The proof checks each clipped order and characterizes admissibility under a shared key. [Profiles](../src/Zodiac/Profiles/Statements.lean) counts a distinguished block with any number of disjoint unordered pairs among the remaining cells. With block size three, three pairs and 13 cells, the count is 900,900. The [search results](reversal.md) use that comparison population.

## A separator interpretation

[Separators](../src/Zodiac/Separators/Statements.lean) treats the circled signs as three spaces. Under the [framed hypothesis](separators.md), the seven signs between the two Os carry RADIANS. [Framed](../src/Zodiac/Framed/Statements.lean) classifies the room for INCHES for every resulting short reading, counts each cost class, and identifies the possible replacement letters for its initial I. The premise that the spaces and frame were intentional remains a hypothesis.

## Counts by letter capacity

[Intersection, Census and Support](../src/Zodiac/Capacities/Statements.lean) count distinct Z13 readings under the two solved key profiles, separately and together. [The inventory study](inventory.md) distinguishes the proved Z13 capacity tests from the additional construction of a full key with the same capacities.

## Bounds on language searches

[Global and MissingMass](../src/Zodiac/Search/Statements.lean) give sufficient conditions for a search to certify a winner and a bound on the number of unseen competitors. They apply to exact arithmetic under the stated probability assumptions. The measured floating-point scores and the trained language model remain empirical.

[Components](../src/Zodiac/Components/Statements.lean) proves rules for summing independent local costs and retaining enough distinct alternatives under products, unions and a shared Boolean requirement. [Threshold and ExactBelow](../src/Zodiac/Components/Covers.lean) explain which rankings can be recovered from a truncated list. The [search comparison](components.md) evaluates the finite implementation independently.

## Repaired words and joint ambiguity

[Spelling](../src/Zodiac/Spelling/Statements.lean) formalizes the single-edit filter and restoration after dropping a position. [The book control](word-edits.md) has one acceptable repair and placement in the specified search. [Multiplicity](multiplicity.md) proves a uniform lower bound on the remaining Z32 strings. [Catalog](../src/Zodiac/Catalog/Statements.lean) characterizes all legal sign groups by 18 maximal cycles or 164 minimal exclusions, then proves the unique minimum set of ten signs for independent additions. [Grid](../src/Zodiac/Grid/Statements.lean) gives the exact product once those signs have been fixed, including the full count in the book control.

## Counting repeated appearances

[Appearances](../src/Zodiac/Appearances/Statements.lean) proves the two-variable inversion that [the complete-key study](mass.md) uses to count coinciding placements only once. [Narrow](../src/Zodiac/Narrow/Statements.lean) proves the three-parameter description and exact count of the 6,069 possible readings for the [smallest nonempty placement](narrow.md).

## Word models and spelling

[Mixture](../src/Zodiac/Mixture/Statements.lean) proves the whole-path averaging identity and a lower bound for retention of each component. It also gives a counterexample to unrestricted odds rescaling. [Spacing](../src/Zodiac/Spacing/Statements.lean) proves the substitution counts under a partial observation and how they compose across adjacent text. [Blind](../src/Zodiac/Blind/Statements.lean) proves optimality from the stated row and column costs and checks which candidates in the [fixed screens](sign-check.md) strictly improve the cyclic schedule. The linguistic screens are inputs.

[Boxes](../src/Zodiac/Boxes/Statements.lean) treats general sets of permitted letters, proves the emission count for zero or one discrepancy and gives an addition rule for disjoint alternatives. [Bounds](../src/Zodiac/Bounds/Statements.lean) proves that bounds on exact paths and paths within one change compose across adjacent words and remain valid after summing. The resulting pruning condition retains ties. The [computed word scores](short-words.md) are separate measurements.

## All possible placements of two unit words

[Covering](../src/Zodiac/Covering/Statements.lean) proves that exactly 22 of the 420 placements suffice to cover the short readings, and proves the lower bound. [Choices](../src/Zodiac/Choices/Statements.lean) characterizes every smallest selection, counts the 172,800 distinct sets, and identifies the eleven choices that cannot be removed even if larger selections are allowed. [Panel](../src/Zodiac/Panel/Statements.lean) replaces the existential test by 19 rows of allowed letters and a fixed list of conflicts. [Total](../src/Zodiac/Panel/Total.lean) proves that the union contains 23,023,311,208 short texts. The [explanation](covering.md) distinguishes a cover of short readings from the set of complete pairs.

## When a word can be misspelled

[Repairs](../src/Zodiac/Repairs/Statements.lean) bounds the minimum number of letter substitutions in the two words for every extendable Z13 reading. Each occurrence of the circle's value must change. Changing all occurrences of values on the four repeated signs always suffices, and the sharp worst case is eight. The [exact cost rule](short-limits.md) applies when A, N and M have values outside the nine letters in the words.

[Sites](../src/Zodiac/Sites/Questions.lean) classifies **all 26 choices** of a single substitution or omission at the thirteen unit positions. If one location alone can rescue the two words, eight of the substitution sites and five of the omission sites force the original letter onto a repeated sign of Z13. The proof supplies a witness for each location and counterexamples wherever that implication fails. The E of INCHES forces a repeated sign under either operation. ONTHEDEFEATOF is one example, with no claim that it was intended. The [word frequencies](short-frequency.md) and [distribution of repairs](short-sites.md) are measured separately.

[Regions](../src/Zodiac/Regions/Statements.lean) proves that overlaps can be removed without losing readings, and that the first eligible cost counts each reading once. [Rules](../src/Zodiac/Regions/Rules.lean) connects a letter's already assigned signs and its optional signs to the cycle catalogue. It proves that rejecting a forbidden required group, eliminating impossible extensions, accepting all subsets of a legal group and splitting on membership preserve the exact legal set and its multiplicities. Alternatives that agree on every other coordinate can be merged. [Labels](../src/Zodiac/Regions/Labels.lean) proves that a partition by observation results exists and preserves the weighted sum for every criterion on those results. These are mathematical guarantees for the operations used in the search. They do not certify the C++ implementation, the vocabularies or the computed rankings.

## Reading orders and the symmetry of K

[Orders](../src/Zodiac/Orders/Statements.lean) gives a recovery map between orders, proves the exact populations and checks 178 distinct sign strings from affine orders and the Z340 ending. [Symmetry](../src/Zodiac/Symmetry/Statements.lean) proves that exchanging K and the crosshair is the only change preserving all possible texts under the short cycle rule. Adding Z32 breaks that symmetry. [Swap](../src/Zodiac/Swap/Statements.lean) counts both kinds of loss, and [Distance](../src/Zodiac/Distance/Statements.lean) proves that every other sign order loses strictly more texts. The [explanation](symmetry.md) distinguishes set size from measured word weight.

## Conditional tests of two short words

- [Turns](turns.md) states the minima for breaks and skips imposed by NOT and MAN when both unit words are available. [Pruning](../src/Zodiac/Pruning/Completion.lean) explains when deleting unassigned signs preserves feasibility. The result includes a constructive extension.
- [Phrasing](phrasing.md) separates independent block products from one-substitution mixtures. [Competition](competition.md) counts all 26⁷ intended texts, those within zero to two changes of a short key and the combinations scanned. The empirical ordering of the words is a separate computation.
- [The two nearest key readings](free.md) of I AM NOT ONLY MAN imply an exact lower bound of four skips with the long units. At four skips there are six layouts and exactly 749,400,558,338,132,820 long readings.
- [Number words](numbers.md) gives the unique one-change pair under those assumptions and proves there are still 185,220 texts. [The reverse test](precedence.md) proves that even compound number words require a third discrepancy somewhere if both numbers precede their units. Its [census](../src/Zodiac/Precedence/Totals.lean) verifies the two single-token placement counts.
- [The language test](surroundings.md) uses a [substitution count](../src/Zodiac/Substitution/Statements.lean) equivalent to literal enumeration and a [calibration identity](../src/Zodiac/Planting/Statements.lean) for balanced sets of bijections. Those results do not certify that the writer sampled from the models.

## Repeated pairs and shared positions

The [interval study](intervals.md) compares both ciphers with other arrangements of the same multiplicities. The raw-file checks and counts are formalized in [Transcription](../src/Zodiac/Intervals/Transcription.lean), [Long](../src/Zodiac/Intervals/Long.lean) and [Short](../src/Zodiac/Intervals/Short.lean). A span sum of 63 in Z32 alone forces intersection. Lean verifies 3,276 short layouts and 119,604 long layouts under the broad spacing criteria.

For fixed Z32 pairs the [five-position study](shared-positions.md) finds 25 of 65,780 possible shared sets under two observed inequalities. The [fixed count](../src/Zodiac/Intervals/Fixed.lean), [gap criterion](../src/Zodiac/Intervals/Hiding.lean) and [unrestricted count](../src/Zodiac/Intervals/Starts.lean) have separate proofs. In the 455-case capital-letter comparison the [rank proof](../src/Zodiac/Intervals/Ranks.lean) shows that three sets pass the printed cutoffs and nine do at least as well when each can choose its cutoffs. This distinction does not depend on the C++ simulations.

## Two edits with changes of position

The [edit path study](edit-paths.md) covers insertion, deletion and adjacent transposition in addition to substitution. [Paths and Readings](../src/Zodiac/Typos/Readings.lean) classify every compatible two-edit path from IAMNOTONLYMAN. [Escape](../src/Zodiac/Typos/Witness.lean) proves that intact numbers require swapping IA. [Price](../src/Zodiac/Typos/Minimum.lean) proves a sharp minimum of five cyclic skips over nonempty concatenations of number tokens.

[The wider anchor result](prefix.md) uses just NOT and MAN. The [forced positions](../src/Zodiac/Prefix/Forced.lean) and [counting proof](../src/Zodiac/Prefix/Totals.lean) show that 25 of 676 fillings are feasible at four skips, 21 at three. Explicit keys attain every allowed filling.

## The Z340 reading sequence

[Two projections of the route](diagonal.md) reproduce all 153 initial cells and show why a one-row diagonal contradicts the short anchor. [The six-cell count](../src/Zodiac/Diagonal/Singles.lean) handles any five singleton sites. [The panel counts](../src/Zodiac/Diagonal/Panel.lean) condition on the hook and crosshair. The historical text search and post-selection checks are separate C++ results.

## Rechecking the work

Use the version in [lean-toolchain](../lean-toolchain) from the [Lean releases](https://github.com/leanprover/lean4/releases). Run these from the project root with that toolchain on PATH.

```sh
lake build
lake env lean -DwarningAsError=true tests/Zodiac.lean
lake check --paranoid --json
```

The [test entry point](../tests/Zodiac.lean) typechecks the main statements and audits transitive axiom dependencies in the project namespace. Only propext, Classical.choice and Quot.sound are allowed. The finite certificates reduce inside Lean's kernel. No compiler or external computation result is imported as a proof. C++ searches and statistical estimates are separate experiments unless a theorem explicitly covers them.
