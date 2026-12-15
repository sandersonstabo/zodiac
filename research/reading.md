# How many corrections affect a search?

A change in a word can leave all the repeated symbols consistent. In that case a fresh key can absorb the change. For example, the conventional correction of FAN to FUN in Z340 changes a character, but a passage containing just one occurrence of the crosshair still places no repetition constraint on its value. If another crosshair stands for A in that passage, the correction creates a conflict.

I reconstructed both known messages from their signs, [keys and reading orders](../data/sources.md). All 730 positions agree exactly with the stored readings. I excluded the last 18 signs of Z408. The proposed edits are hypotheses for a sensitivity test. A typing error, a choice of spelling, an enciphering mistake and a mistaken modern reading can look identical here.

| Message | Length | Windows | Different letters, ignoring gaps | Inconsistent repeats, ignoring gaps | Any change including gaps | Minimum cost 0 / 1 / 2 / 3 including gaps |
|---|---:|---:|---:|---:|---:|---|
| Z408 | 13 | 378 | 84 | 2 | 109 | 351 / 27 / 0 / 0 |
| Z408 | 32 | 359 | 177 | 85 | 213 | 222 / 124 / 13 / 0 |
| Z340 | 13 | 328 | 126 | 35 | 126 | 293 / 34 / 1 / 0 |
| Z340 | 32 | 309 | 235 | 133 | 235 | 176 / 108 / 10 / 15 |

The 126 and 235 counts reproduce the illustration in the discussion about spelling. Of those 235 longer passages, 102 admit the conventional letters under a consistent key. Every individual passage is allowed its own key. The experiment does not say how many errors will appear in the short ciphers.

For each sign, count its occurrences and subtract the frequency of its most common proposed letter. Add the differences across signs. This is the minimum number of positions that must change to make the key consistent. Several signs can stand for the same letter. With a one-character length difference, charge one for the gap and minimize the remaining cost over all gap positions, allowing a free letter at any missing position. An insertion in the edited reference belongs to a window only when both neighboring characters are inside. Equal-length guesses have no gaps in this calculation. The extra R in FORREST and missing I in EXPERENCE are far enough apart that none of these windows crosses both gaps.

## A control problem

Z13 has five constraints from repeated signs. No 13-character stretch from either solved message has five. The maximum is three for Z408 and four for Z340, even if one uses Z340's printed order. For Z32's three constraints there are 39 comparable Z408 stretches and nine Z340 stretches in reading order. These windows overlap heavily. They are examples for testing a method, not independent trials. The [earlier simulations of homophone rotation](https://thezodiacarchive.com/findings) also find unusual repetition in Z13.

Use both the actual signs and synthetic tests with the target frequency profile. A synthetic control can use the same counts as Z13 while putting the repetitions in different places. None of the 706 literal passages fits its exact five positions in straight reading order.

Run `build/reading` from the project root to regenerate the [distributions](results/reading.tsv). The [tests](../tests/reading.cpp) check reconstruction, boundary gaps, minimum costs and consistency with the original strict matcher.
