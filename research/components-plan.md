# Is the beam cutoff hiding the best score?

A [width-32 search](infill-plan.md) seldom recovered the full answer in masked 32-letter passages. That result could reflect the language score, the loss of competitive branches, or both. This follow-up uses the corrected seven-transcript input and the same short-context prediction rule. It does not assume that the neural network has local dependencies.

## Comparisons

* Use each open mask, with its original gap order, for all solved and Brown trials. Compare general, writer and, on the solved messages, opposite-message adaptation. Determine the global best score and whether the planted answer is among the best 32. Compare the original beam's winner with the global result. Report ties separately from search mistakes. Quantize conditional negative log costs to units of 2 to the power of minus 32 and accumulate with integers. Check winning strings by evaluating them in the original probability code.
* For the 19 four-correction placements, compute the best score and runner-up subject to each of the original constraints. Check the best unconstrained, shared key and inventory answers. Also check the two YOU AND cases. Keep all unit words and short-side assumptions unchanged. Reconstruct a full key for every constrained answer. Compare the corrected width 32 and 512 runs, counting search losses and equally scoring alternatives. Do not promote a score winner to a decipherment on this basis.
* Separate gaps when no conditional factor can depend on letters in both groups. For the rows allowed by the cipher constraints, require the same row across all groups. Where the inventory demands F or M, track that event across the entire word. Do not renormalize the next-letter weights after imposing the key constraints. Verify the factorization and threshold rules on reduced alphabets and with Lean proofs of the underlying mathematics.

The beam and integer scores use different precision. A result within the rounding bound will be reported as unresolved at that precision. Agreement between implementations tests the search. It cannot establish that this scoring rule generated the messages.
