# Does changing the short reading order explain the word deficit?

The [printed-order result](short-words.md) leaves 17.85% of the possible short readings but just 0.148% of the short word weight after adding two literal unit words in Z32. The main question here is how often that discrepancy persists in other readings of the same signs.

Keep the exact [cycle model](rotations.md) on the printed signs of both ciphers. Decode with that key, then read the short cells in another order. Leave Z32 as printed. This tests a rearrangement before assigning signs when enciphering. In every order, the same short keys remain possible and each has one reading. Only their language weights change. A rearrangement of signs after enciphering would give a different model.

## Comparisons chosen before computing the word weights

- Compare the first thirteen cells of the [Z340 ending](reversal.md) with identity. Also report all 22 offsets on that ending. Retain each offset once in the mixture even if two induce identical sign strings.
- Compare the specific shift beginning with sign seven suggested by [the column alignment](alignment.md) and the forward stride of 19 from the first cell. Nineteen reduces to six here. Z340 did not use a simple modular stride on a single line. This is an analogy. Test all 156 affine orders with constant step from 1 to 12 and start from 1 to 13, including the unaltered order.
- Use 255 independent random permutations as a descriptive comparison. For each integer n from 1 through 255 form a permutation by sorting the zero-based indices i by the SHA-256 digest of the ASCII string `z13/order/n/i` with ordinary decimal numbers. No rerolling or selection by spelling.

Use the same full writer vocabulary and the previous literal and optional substitution channels, with complete and clipped edges. Whole edges with optional substitution remain primary. For each order report the total language weight among keys satisfying the shared cycles, the total that also allows both unit words, and the ratio. The main comparison is the latter fraction relative to 17.85%. Check numerator and denominator separately. A large ratio with little absolute weight has a different meaning from a strong numerator. Summarize families with the ratio of their summed weights and give ranks counting all ties. Check an individual proposed route against the controls. A selected maximum over several orders will not be interpreted as a preselected route.

Use integer weights. Report leading paths as illustrations and measure their contribution after summing over spellings and divisions for the emitted text. Validate the printed result against the previous method, independently check the routes, weights of the leading strings and key constraints, and prove the invariance of the underlying population in Lean. The invented permutations and other reading orders are comparisons on the same two samples. They cannot validate a historical claim.

## Follow-up to the symmetry proof

The [rigidity theorem](../src/Zodiac/Symmetry/Statements.lean) reduces equivalence of the Z13 languages to a swap of the crosshair and K when considering Z13 alone. I found the swap while investigating the route counts. This is a separate, exploratory test.

Count how many shared-cycle readings cease to work under that swap. Repeat with the two units. Separate those excluded by Z32's three-sign rule from those that pass it but fail the unit placements. Check whether adding the units makes the swap more informative. For each word model compare the relative weight lost with the relative number of strings lost. Inspect the weight given to the remaining ambiguous texts rather than selecting one of them as an answer.
