# Integrating Z13 while assigning the long message

There is a discrepancy between sequential estimators, especially with the Z340 inventory and uniform draws. Both orders should agree. Estimates when reading the longer text first sometimes have large contributions from single groups. Construct a third estimator for the one-sign endpoint, using all 26 × 25 × … × 19 short assignments. The earlier [repair calculation](repairs-plan.md) is restricted to a small subset. Here every injective short key is allowed, without using the trigrams, word placements or any suspect list.

## Eliminate three letters

In printed order, write X as a e n z o k o m o h n a m. The five shared plaintext letters appear in Y in the order h a m e z. For each assignment to those five, sum the exact probability of the short plaintext over all choices for n, o and k. All eight letters must differ. With at most four letters of context, and holding o fixed, the probability is the product of the following terms.

| Positions in X | Free letters on that part |
|---|---|
| 1–2 | None |
| 3–5 | n |
| 6–7 | n, k |
| 8–10 | k |
| 11–13 | n |

A matrix indexed by n and k suffices for each o. Set the diagonal to zero, mask the occupied letters and sum by ordinary matrix multiplication. Let F(h,a,m,e,z) denote the sum for the five letters. As a check, summing all entries must recover the [earlier exact mass](results/emission/effects.tsv). Compute every entry once per language model. Check an independent direct enumeration on a smaller alphabet. In a second use of the contraction, multiply each possible n, o, k by its remaining fraction of slots, conditional on the assignments in Y. Call that result G. Then 0 ≤ G ≤ F. For an agreement on the five shared positions the required unlabelled contribution of X given Y is G divided by the product of the five shared letters' capacities. It is zero if those letters are not distinct.

## Estimate Y

Use conditional prefix weights from F divided by those capacities at the five positions in Y. Apply G/F after Y is complete to account for all three required absences. Compare to the existing [joint estimates](results/emission/joint.tsv) and the finite repair class. Record the weight assigned to the suffix letters of X and the proposed letters RAN in Y. Report the numerical uncertainty across independent groups and the extent to which changing the language model alters the inference. Generate X at reset with both spans and after the whole word IS with span five. Generate Y at reset. Use the five inventory and error choices from the other tests.

This tests the one-sign endpoint only. The many readings still permitted by this endpoint and its sensitivity to an assumed alphabet make it inappropriate to treat a leading guess as a decryption.
