# What the proposed links require us to ignore

Use the printed X = Z13 and Y = Z32 with a single sign-to-letter key. A cycle is an ordered list of different signs for one letter. For each message the signs representing that letter must read as a contiguous part of repetitions of that cycle. The starts can differ. “Keeping” a position means testing it in that cycle condition. Displayed plaintexts and proposed links still refer to the original messages and the original key. No deletion of a character from a historical document is inferred.

## A sharp bound without guessing words

Test the proposed alignment of X1–5 to Y26–30, optionally X6 to Y31 too. Only three equalities matter for this bound. Positions are one-based.

| X sign | All X positions | Linked Y sign | All Y positions | X observations necessarily omitted if Y stays intact |
| --- | --- | --- | --- | ---: |
| A | 1, 12 | C | 1, 26 | ≥ 1 |
| N | 3, 11 | L | 28 | ≥ 1 |
| 0 (circled sign) | 5, 7, 9 | P | 30 | ≥ 2 |

If two identical retained signs occur in X, a *different* sign for the same letter appearing in Y has to be in the cycle. A full trip back to the repeated sign passes through it. C, L and P are all absent from X. Other homophones cannot repair this. The [proof](../src/Zodiac/Retention/Absence.lean) filters to two signs, so it covers arbitrary keys, cycle lengths, alphabet sizes and rearrangements. It only needs at least one occurrence each of C, L and P somewhere in the other text. In particular it survives any deletion of the O sign in Y.

At most nine X positions can remain. At nine we have retained all of E, z, K, both M signs and [, plus one representative of each row above. If X1–6 stay, the sole way is to omit X7, X9, X11 and X12, giving `AENz0KM[M`. Requiring all retained signs to be different leaves at most eight. With the same six fixed, omit X8 or X13 too. The resulting strings are `AENz0K[M` and `AENz0KM[`. Without fixing the prefix the [indexed subset enumeration](../src/Zodiac/Retention/Lists.lean) gives twelve nine-position choices with twelve different strings. At eight and all different, 24 choices give 20 strings. Omitting the first M can make X7 and X9 interchangeable.

## What happens at M

Assume the eight X signs stand for different letters, and a key already fits Y and one occurrence of each X sign. Under [fixed period lengths](../src/Zodiac/Retention/Period.lean), testing any reordering of any submultiset of X works exactly when each repeated retained sign has period one. With the links, [this reduces](../src/Zodiac/Retention/Rule.lean) to the bounds above and a single test for M. Using the two profiles of numbers of signs per letter, once each with the same key, requires its letter to have period one in **both**. It may use C, G, M or V on the measured profiles. Raising zero counts to one also allows J, K, Q, X and Z.

| Both profiles | Links | Eight positions, original X texts | Nine positions, original X texts |
| --- | ---: | ---: | ---: |
| Measured | 5 | 222,066,432 | 49,337,568 |
| Measured | 6 | 86,362,416 | 20,318,256 |
| Raised zeros | 5 | 872,182,080 | 341,288,640 |
| Raised zeros | 6 | 265,446,720 | 108,591,840 |

These count distinct 13-letter strings with a completion, before language constraints, for a fixed maximal selection of each kind. They do not multiply by alternative subsets or count Y completions. The values follow from [eight-position counts](../src/Zodiac/Window/Counts.lean) and a [refinement by the letter at X8](../src/Zodiac/Retention/Totals.lean). The latter establishes that nine is attainable even with both measured profiles and all six links.

The [two AND readings](conjunction.md) fix M by Y10. `ONE INCH AND A RADIAN` at Y9 gives N, with periods four and five. `TWO RADI?NS AND AN INCH` at Y7 gives R, with periods three and five. **Both readings require all five extra X occurrences to be disregarded** under either profile convention. Every ordering that keeps just one representative per sign works in their place. Thus this relaxation supplies no evidence for the order of X.

## Dropping the historical period assumption

With freely chosen cycle lengths, keeping both M signs requires that no other sign in Y represent that letter. This is [necessary and sufficient](../src/Zodiac/Retention/Free.lean) given distinct X letters, the three links and the reduced rotation test. The exact AND wording already gives N to both M and ? at Y10 and Y13. Its eight-position bound needs neither distinct X letters nor prescribed periods. The changed wording can reach nine. The [witness family](../src/Zodiac/Retention/Witness.lean) supplies complete keys for all eight tested values of the unknown letter in `RADI?NS`, including the measured-profile subset G, M, V. These are existence examples with freely chosen filler. Their plaintext is not evidence of the writer's intent.

This is a cost of an assumed alignment. The actual two short messages have not been shown to share a key or follow a strict rotation. In particular, see the [controls with known keys](diagnosis.md).

```sh
lake build Zodiac.Retention.Lists
```
