# The one sign swap that Z32 resolves

Under perfect rotation in the printed order, Z13 alone cannot distinguish the crosshair and K by the **set of admissible texts**. Exchange their positions in a proposed reading order, and exactly the same texts remain possible. Z32 breaks that symmetry under a shared key, even if we know none of its words. It distinguishes only 0.15357% of otherwise eligible shared readings. That is too little on its own to choose an order.

## What is being exchanged?

Keep the key rule on the actual sequence of cipher signs. After assigning letters, read the cells in any proposed order. Compare two such orders. The [transcription](../data/sources.md) gives the printed order first. The second line is the closest distinct order under either shared model.

```text
AENz0K0M0[NAM
AENK0z0M0[NAM
```

The two orders differ at cells 4 and 6. The sign z denotes the crosshair, 0 denotes the three circled marks considered as one sign, and [ denotes the hook. A change in reading order does not alter the signs used to assess rotation. The key can differ between explanations of one given text.

## Identifying the signs

Connect two signs if no admissible key allows them to stand for the same plaintext letter. The [Lean proof of the graph](../src/Zodiac/Symmetry/Edges.lean) applies under each of the three models, namely short cycles, shared cycles, and shared cycles with both exact unit words in Z32. Its converse gives an explicit key for each pair that can have a common value.

| Sign | Conflicts | Count | Has a neighbor with four conflicts |
|---|---|---:|---|
| 0 | A, E, N, z, K, M, [ | 7 | Yes |
| M | 0, E, z, K | 4 | No |
| N | 0, A, E | 3 | No |
| E | 0, N, M | 3 | Yes |
| A | 0, N | 2 | No |
| z | 0, M | 2 | Yes |
| K | 0, M | 2 | Yes |
| [ | 0 | 1 | No |

Two orders that allow exactly the same strings must correspond sign by sign. There is an admissible reading with eight different letters, which recovers the equalities among positions. Moreover the correspondence must preserve this graph. The last two columns distinguish every vertex except z and K. For Z13 alone the graph encodes all the restrictions. For shared cycles, N and the hook together rule out both M and z from sharing their letter. K does not face that second restriction. A concrete test assigns N, K and the hook all G and gives each of the other signs a different non-unit letter. This is legal until z and K exchange positions.

[Lean proves](../src/Zodiac/Symmetry/Rigidity.lean) that these are the only two possibilities for equal languages in Z13 alone. With shared cycles, equality requires identical sign strings. The same holds with the two units added. This is an identifiability result about the entire set of possible texts. Observing one particular text would generally be insufficient to recover its order.

## How small is the difference?

For a shared reading, the swap fails precisely when **N, K and the hook have one common value**. Choose the circle in 26 ways, their common value in 25, M in 24, A in 24, and E and z in 23 ways each. This gives 198,057,600. For the two units, all 420 placements have to be allowed as alternatives when testing the new order. The [proof](../src/Zodiac/Swap/Units.lean) accounts for overlaps and distinguishes failures of the three-sign condition from failures of the word constraints.

| Constraint | Readings before the swap | Lost | Lost fraction |
|---|---:|---:|---:|
| Z13 cycles alone | 129,392,640,000 | 0 | 0% |
| Shared cycles | 128,970,316,800 | 198,057,600 | 0.15357% |
| Shared cycles and two units | 23,023,311,208 | 54,960,558 | 0.23872% |

With both units, 34,604,384 fail the shared-cycle test. Another 20,356,174 meet that test but no longer permit both units. These are counts in one direction. The reverse direction gains exactly as many different texts. All of the counts hold for **every starting order**, because each simply rearranges the same keys.

## Is any other order closer?

**No.** Take any sign order. Exchanging z and K gives the unique closest distinct order by number of strings lost. This holds among every permutation of the thirteen cells, including rearrangements of several signs at once. Identical sign strings produced by swapping copies of a repeated sign count as one order.

| Test | Exact loss on exchanging z and K | Lower bound for any other distinct sign string |
|---|---:|---:|
| Shared cycles | 198,057,600 | 3,315,312,000 |
| With both words | 54,960,558 | 98,017,920 |

The right column gives lower bounds, which might not be sharp. [The theorem](../src/Zodiac/Distance/Closest.lean) covers arbitrary lists using the same set of signs, even if their multiplicities differ.

To see why, try all eight letters distinct, then identify just one allowed pair of signs. There are sixteen allowed unordered pairs. If every such test also works in the other order, the map of sign positions preserves all the constraints of Z13 alone. The [completeness proof](../src/Zodiac/Distance/Probe.lean) makes that implication precise. Thus outside the special swap, at least one test must fail in at least one direction. Every injective relabeling of that test still fails. There are at least 26 × 25 × … × 20 such strings with shared cycles. Using only the seventeen letters outside the unit words gives at least 17 × 16 × … × 11 strings that still allow those words. The two differences have equal sizes because the populations are invariant. The [labeling argument](../src/Zodiac/Distance/Labels.lean) and [transfer proof](../src/Zodiac/Distance/Extend.lean) justify these steps without enumerating orders.

## Do the words make it easier to decide?

The [comparison](orders-plan.md) used the same spelling-tolerant whole-word channel as the [short study](short-words.md). Divide each weight by the total under the original order. Removed and added refer to the two set differences. The final column includes all unchanged weight.

| Vocabulary | Units | Removed | Added | Swapped / original |
|---|---|---:|---:|---:|
| [Books](results/swap/book.tsv) | No | 0.11771% | 0.09066% | 0.999729 |
| [Contemporary](results/swap/contemporary.tsv) | No | 0.10296% | 0.08691% | 0.999840 |
| [Writer](results/swap/writer.tsv) | No | 0.08564% | 0.07674% | 0.999911 |
| Books | Yes | 1.23837% | 0.17328% | 0.989349 |
| Contemporary | Yes | 1.17723% | 0.16210% | 0.989849 |
| Writer | Yes | 1.09336% | 0.12352% | 0.990302 |

With the writer mixture and both units, 82.22% of the removed weight comes from failures of the shared-cycle rule. The single text FROMTOTFTOOFF accounts for 46.06% of that portion. The model likes the words FROM TO OF TO OFF with one change. This illustrates why multiplying word frequencies is a poor test of grammatical coherence. Under clipped edges and literal spelling, the same model slightly favors exchanging the signs, by a factor of 1.00181.

## Checks

The [C++ comparison](../src/short/swap.hpp) directly subtracts sets of keys in both directions, without using the shortcut about N and the hook. The [independent Python check](../src/short/swap.py) verifies all 72 selected scores and eligibility differences from the word frequencies and cycle completions. The [Lean statements](../src/Zodiac/Swap/Statements.lean) concern exact counts and logical implications. They do not include the measured word weights. Each vocabulary uses overlapping source material.

Use the [same inputs](short-words.md#checks-and-reproduction) and pass the three vocabularies as below.

```sh
build/short_swap build/inputs
build/short_swap build/inputs build/outputs/spacing/terms.tsv
build/short_swap build/inputs build/outputs/spacing/terms.tsv writer
python3 -m src.short.swap research/results --inputs build/inputs --terms build/outputs/spacing/terms.tsv
```

Related work includes a [joint key study](https://github.com/winchxyz/zodiac-z13-z32/blob/main/REPORT.md) and [comparisons of repetition across ciphers](https://thezodiacarchive.com/findings). I did not find a prior statement of this graph and symmetry theorem in the material checked. That search cannot establish priority.
