# Does a reading route rescue either old key?

**Neither historical key gives a convincing pair.** With either key and every route family, the optimized pair scored below all 77 positive controls. A direct Z340-key completion on the short side looks unusual in a broad shuffle. That observation is sensitive to which assignments are exchanged. It has [prior precedent](https://github.com/winchxyz/zodiac-z13-z32/blob/283893b0f6ebf50c8e84f2fa9a45e3311d04c398/REPORT.md).

## Joint test

Under the Z340 alphabet the short message starts with DREA. Under the Z408 alphabet it starts with WEED. Both have six known signs, an unknown repeated three times and the hook shared with Z32. The Z340 alphabet leaves two signs unknown in Z32, including that hook. The Z408 alphabet leaves four unknown in Z32, including a repeated sign. Reusing an alphabet is a strong assumption given that [42 of 47](shared-traits.md) common signs change meaning between the long messages.

For each key optimize over every possible completion of the missing signs, retaining one shared value for the hook. In the wide search, independently choose any starting point and coprime step for each message. There are 156 × 512 = 79,872 route pairs. The 20 paired routes are a separate family that includes diagonals with holes. All scores use the [predeclared setup](reuse-plan.md). Larger scores are better.

| Alphabet | Routes | Best joint log score | Shuffled keys tying or beating it | Restricted shuffles | Known answers tying for best or winning |
|---|---|---:|---:|---:|---:|
| Z340 | Direct | −162.77 | 516 / 999 | 640 / 999 | 50 / 77 |
| Z340 | Paired | −142.38 | 204 / 999 | 321 / 999 | 50 / 77 |
| Z340 | Independent strides | −138.61 | 813 / 999 | 916 / 999 | 8 / 77 |
| Z408 | Direct | −159.42 | 625 / 999 | 727 / 999 | 32 / 77 |
| Z408 | Paired | −139.44 | 367 / 999 | 449 / 999 | 32 / 77 |
| Z408 | Independent strides | −125.32 | 368 / 999 | 478 / 999 | 5 / 77 |

The strongest joint outcome has a randomization tail of 0.205 before accounting for six searches. Every adjusted value is 1. Larger route searches can win by combining different fragments. For example, the best Z340 stride pair ends the short side with DREAMER, but the corresponding Z32 text has no coherent reading. All [maximizing strings](results/reuse-readings.tsv) are solver output. The last two columns let the hook differ between sides.

The last column above measures the risk of optimizing the wrong completion. It uses [77 paired extracts](coupling.md) from Z340 and Z408 with newly planted signs matching both repetition profiles and all five shared signs. Use the true assignment where the selected alphabet would have an entry, hiding the rest. The correct pair scores at most the fitted maximum by construction. Count equality, including ties. Every trial has its true reading in direct order, which all three searches contain. The independent stride search also covers every composition with a planted affine route because invertible strides form a group. Restricting the search was essential for recovering the exact wording. With more freedom, the optimizer often found a higher scoring wrong answer even with many correct letters. These passages overlap and need enough repeated letters to be plantable. They are an imperfect proxy for names, symbols or short numerical expressions.

## Why does Z13 alone look promising?

After seeing the joint experiment, I counted the direct Z13 upper tails exactly with the same scorer and the same two free signs. For each known sign, draw a different label from the permitted pool. Equal letter values on different labels count separately. Include ties. The tighter comparisons have much smaller sample spaces.

| Conditioning on known assignments | Number of permutations, Z340 / Z408 | Z340 tail | Z408 tail |
|---|---:|---:|---:|
| Any signed entry covering either message | 342,014,400 / 213,127,200 | 1.1612% | 5.7982% |
| Same six entries on Z13 | 720 / 720 | 4.4444% | 7.5000% |
| Same six, preserve single vs double in Z13 | 36 / 36 | 5.5556% | 8.3333% |
| Same six, preserve shared vs private | 48 / 48 | 6.2500% | 6.2500% |
| Preserve both partitions | 4 / 4 | 25.0000% | 25.0000% |

Under Z340, 3,971,187 assignments score better and 216 tie in the broadest comparison. This includes 7,609,640 different six-letter assignments, weighted by the numbers of ways to realize them with distinct signs. Preserving both partitions allows just the exchange of A with M and E with the crosshair. The actual order wins under **both** historical keys in this four-way comparison. The result gives no unique reason to choose Z340. All these comparisons are conditional on the language model, historical alphabet selection and route choice.

## How to check

- Run `build/reuse build/inputs > build/outputs/reuse.tsv 2> build/outputs/readings.tsv`. Use the [local language inputs](validation.md). The output includes 999 shuffles per condition plus both sets of planted trials per historical alphabet. The [summary](results/reuse.tsv) counts scores greater than or equal to the key, and counts equality to the corresponding known score for planted cases. For the joint comparison the known score is the sum of both known scores. The run hash is `5ca46a0510254aab1945d1b458cde1d6fe488de8a6e57167be779b25e855099d` on this build. Two runs with different thread counts agreed byte for byte.
- Run `build/conditional build/inputs` to regenerate the [exact counts](results/conditional.tsv). The [counter](../src/conditional.hpp) groups permutations with the same letter sequence, multiplying each branch by its remaining number of sign choices.
- [Log probabilities](../src/logs.hpp) use the author mixture from [validation](validation.md), rounded per letter to the nearest 0.00001 natural-log unit. The [optimizer](../src/factors.hpp) represents each conditional score as a table over the missing signs in its five-letter context. Eliminate a private sign by summing all tables that depend on it and maximizing over its 26 values for each assignment to the remaining signs. Keep the shared hook until the end. At fixed hook value, [the two sides](../src/reuse.hpp) can be optimized independently within each allowed route pair. For independent strides, maximize each side over strides first. This gives the same maximum as enumerating every pair. The tests compare against direct exhaustive search, including four unknowns, repeated variables, hidden signs in adjacent positions, and exact reconstruction.
