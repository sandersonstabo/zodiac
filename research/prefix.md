# Which letters remain after requiring complete numbers?

Start only with NOT at 4–6 and MAN at 11–13 as in the [published anchor hypothesis](anchors.md). This fixes eleven short letters and leaves A?MNOTONO?MAN. With two intact long word blocks and at most four skips, the shape is **A?MNOTONOIMAN**. The one remaining gap is cell 2, the sign E.

| Maximum skipped signs | Possible letters at cell 2 | Number of short texts |
|---|---|---:|
| Two | None | 0 |
| Three | All except A, I, M, N and O | 21 |
| Four | All except O | 25 |

This is an equivalence under [the model](edit-paths.md). The number strings may contain any positive number of the listed tokens. The [July postscript](https://www.zodiackiller.com/LL5HR.html) gives the topic. It does not specify the words, grammar, route, key or number of skips. With just the unit words and no mandatory numbers, [the corresponding counts](turns.md) were 0, 22 and 48. Enforcing intact numbers at three skips therefore eliminates only one of the 22 readings. It eliminates the possibility of starting AIM.

## Derivation

The [layout proof](../src/Zodiac/Typos/Layout.lean) and [late-start exclusion](../src/Zodiac/Typos/Minimum.lean) apply to every filling of both gaps. A late placement would exhaust the budget on the two short letters A and N, and force a conflict on X. That leaves the [early placement](../src/Zodiac/Prefix/Early.lean), with RADIANS starting at 5. The hook at 8 has to mean I. The duplicated sign at 6 and 14 means A. No number token contains A. Thus the second number can start no earlier than 15, so INCHES begins between 18 and 23 inclusive.

The first number can have at most four letters. [O and N cannot occur there](../src/Zodiac/Prefix/Letters.lean). The short O already uses the same sign three times. A second O sign would add at least two skips. A new N would leave room only for a perfect transition from the crosshair to M in Z13 and a perfect N cycle throughout Z32. The crosshair first occurs at 29, so there can be no N before M at 10. These restrictions [force FIVE or SIX](../src/Zodiac/Prefix/Opening.lean). Both place an I before the hook in Z32.

At three skips every I transition must be perfect. If E were I, the two short I signs would be E then hook. The same order on the long side would require E immediately before the hook among occurrences of I, yet E appears only at cell 27. [Lean proves this additional exclusion](../src/Zodiac/Prefix/Forced.lean). [A common construction](../src/Zodiac/Prefix/Witness.lean) works for every letter retained in the table, using the same two blocks in both cases. The [two equivalences and exact counts](../src/Zodiac/Prefix/Totals.lean) include necessity and sufficiency.

The rest of each constructed long text is arbitrary. Membership says nothing about the quality of a complete sentence. This analysis gives no reason to read an actual person's name into Z13.
