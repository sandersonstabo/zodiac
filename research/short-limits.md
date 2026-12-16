# How many letters could a Z13 reading force us to change?

The [Lean statements](../src/Zodiac/Repairs/Statements.lean) concern the **minimum** number of substitutions within RADIANS and INCHES. Place both forward without overlap anywhere in Z32, in either order. The same sign must stand for the same letter and signs for each letter must follow one cyclic list, with independent starting points. Hold the thirteen short letters fixed throughout. Other parts of Z32 can be arbitrary.

For any short reading that extends to a shared cycle before we ask for the two words, two easy counts bracket the answer.

* Count how often the value of the triple circle occurs in RADIANSINCHES. The minimum is at least that large.
* Write down the values of the four repeated signs A, N, circle and M. Count every position of RADIANSINCHES containing any of those values. The minimum is at most that large. Repeated values on the list do not increase the count.

In particular when A, N and M are all outside RADINSCHE the circle alone gives the exact answer. This includes zero if the circle's value is also absent.

## Why these counts work

The [circle isolation theorem](../src/Zodiac/Rotation/Exclusions.lean) says the circle is the only sign in either text that can have its value. It is absent from Z32. Every requested instance of that value is a forced change.

For the other direction start with the [four interior placements](interior.md). Each uses thirteen different long signs, none of them shared with Z13. Select a placement whose exceptional letters work with the three single signs E, z and K. That choice is [always possible](../src/Zodiac/Interior/Cover.lean). Delete requirements whose letters occur on repeated short signs, leaving the cipher signs themselves intact. For each such letter the short cycle already works without any new signs. The [remaining requirements](../src/Zodiac/Repairs/Reduce.lean) can only involve short signs occurring once and the placement makes their order possible. The [extension step](../src/Zodiac/Repairs/Attach.lean) completes the key. In that placement every deleted requirement must in fact be a mismatch because its sign is exclusive to Z32. The proof counts those [mismatches](../src/Zodiac/Repairs/Bounds.lean) exactly.

## Eight is necessary in the worst case

In the thirteen requested positions there are nine different letters. Only A, I, N and S occur twice. The [upper bound](../src/Zodiac/Repairs/Interval.lean) reaches eight precisely when the four repeated signs have those four distinct values. A different placement may do better.

The test string `AONDIVISIDNAS` needs all eight changes. It came from a [word-model diagnostic](short-tolerance.md) and carries no claim about the message. There is a useful trap here. Checking conflicts between pairs of signs alone leaves eleven placements that seem to need only seven changes. In every such placement the sign k, immediately before [, would have to stand for D. In Z13 the signs z and [ already stand for D. Of the signs with that value, z immediately precedes [. A shared cycle cannot give [ a second predecessor. The proof uses [this extra exclusion](../src/Zodiac/Repairs/Before.lean) to rule out the apparent savings in [all 420 placements](../src/Zodiac/Repairs/Extremes.lean).

The same file proves that `ONTHEDEFEATOF` needs exactly one change. Its A, N and M represent O, T and F. Its circle represents E. Every compatible long reading must omit E altogether. Changing the E in INCHES is sufficient in a suitable placement. There is no implication that the writer chose this phrase or misspelled that word.
