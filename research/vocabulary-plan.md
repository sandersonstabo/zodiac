# Sensitivity to vocabulary

The book-only model wants to change three adjacent positions near TV SHOW in Z340. TV is absent as a book token. Brown training has 31 occurrences. This secondary analysis follows the [localization comparison](corrections-plan.md) and deliberately revisits that example. It is not a fresh validation.

Create a token model with exactly 80% of the original word distribution including its single-character support and 20% of Brown training. In a second model use exactly 75% of that mixture and 25% of the seven early letter tokens. Strip the Brown token tag before restricting each whitespace token to A–Z. Check that rejoining gives the original training strings. Leave both held-out subsets untouched. Do not add any specific words by hand.

Recompute the fixed passage controls, proposal trials, centered site rankings and all first corrections. The primary sensitivity comparison is whether the spelling effect on 32-letter conditional loss keeps the same direction on each solve, and whether all three TV SHOW alternatives still individually beat leaving the text alone. Record any changes in the ability to rank the 20 working corrections and the best letter at each. Keep the original book results available. This comparison tests word frequencies. It does not introduce dependencies between adjacent words or change the edit probabilities.
