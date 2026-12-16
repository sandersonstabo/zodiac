# Averaging the short-message restriction probability

Add q = 1/8 and 7/8 to the [five prespecified values](sparse-plan.md). For every fixed plaintext, only letters occurring at least twice in Z13 can contribute dependence on q. A once-only letter selects one uniform sign either way, including when that sign is observed or missed in Z32. There are at most six affected letters in a 13-cell text. The probability of a particular subset of k restrictions out of d active letters is q^k (1−q)^(d−k).

For a uniform prior on q use the following seven weights. They integrate each of those terms exactly for d ≤ 6, including the all-or-none cases. They apply to **raw joint probabilities** and separately to each normalizing probability. Compute a ratio only after weighting.

| q | 0 | 1/8 | 1/4 | 1/2 | 3/4 | 7/8 | 1 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Numerator | 549 | 2048 | 2016 | 4004 | 2016 | 2048 | 549 |

Divide by 13,230. Compare to the alternative prior that assigns equal mass to the two endpoints. Averaging q is a sensitivity analysis for an unknown choice, with no historical claim for either prior. The uniform mixture over q gives equal total probability to each possible number of restricted letters before seeing the signs. Its posterior may favor an endpoint region without establishing a specific value.
