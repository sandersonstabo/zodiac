# Is I AM NOT ONLY MAN exceptional?

It wins the [specified search](competition-plan.md) when both substitutions and four skipped signs are allowed and the score uses adjacent words. **Wrong arrangements of the long cipher also make it win.** The [relabeling controls](relabel.md) and [long-text language scores](surroundings.md) do not distinguish this as an intended message. The choice of this phrase followed an earlier look at the two uncertain blocks. This is a hypothesis test within a family selected after looking at Z13.

## What was compared

Write the intended short text as three letters, NOT, four letters, MAN. Treat NOT and MAN as whole words. Every letter, even one in those two words, may differ from the decoded letter within the combined allowance. A second version fixes the six anchor letters in the key too. Both unit words must occur in Z32 with literal spelling, in either order, without overlap. Use printed order and the same key.

[Lean counts](../src/Zodiac/Competition/Census.lean) the complete sets under ordinary substitution before imposing rotation limits.

| Allowed changes | Movable anchors | Fixed anchors |
|---:|---:|---:|
| 0 | 676 | 676 |
| 1 | 102,076 | 85,176 |
| 2 | 5,577,676 | 4,310,176 |

The unrestricted family contains 26⁷ = 8,031,810,176 texts. The [coverage proof](../src/Zodiac/Competition/Coverage.lean) accounts for 6,439,576 distinct short key assignments and 33,175,376 assignment and text combinations within two changes. The counts differ because a text can be close to several key readings. [The program](../src/turns/catalog.hpp) visits the six anchor positions within two substitutions, assigns all 676 possibilities to the other two signs, then distributes the remaining changes across the other seven cells. It takes the least skip cost over placements and keys, counting each intended short text once.

## What changes the winner

With at most two changes and four skips, 3,425,095 texts remain in the movable version. The table gives the rank of I AM NOT ONLY MAN, the fraction of the unconstrained word-model weight kept by this filter, and the winning text's fraction of the retained weight. Neither fraction estimates the probability of a correct decipherment.

| Training | Context | Rank | Retained | Winner share |
|---|---|---:|---:|---:|
| Books | Independent | 600 | 0.344% | 23.23% |
| Books | Adjacent | 1 | 0.542% | 45.99% |
| Books | After IS | 1 | 0.602% | 41.70% |
| Writer mixture | Independent | 303 | 0.325% | 15.67% |
| Writer mixture | Adjacent | 1 | 0.273% | 36.21% |
| Writer mixture | After IS | 1 | 0.313% | 23.81% |

At five skips the four contextual ranks become 3, 3, 5 and 8. Three favor AND NOT ONLY MAN and one favors ALL NOT ONLY MAN. Frequent adjacent words can make poor sentences. See the [full rankings](results/turns/competition.tsv). The program reports skips −1 for no bound.

## What the candidate predicts

The [short key entails six specific layouts](free.md). This is where the proposal can fail. In particular, if both units carry ordinary intact number words, [Lean rules out the proposal within two changes](precedence.md) even without any rotation condition. Permitting one additional substitution in those number words gives [one pair](numbers.md) at four skips and a very weak remaining text.

```sh
OMP_NUM_THREADS=8 build/turn_competition build/inputs/general-words.txt build/fills/sources.txt > research/results/turns/competition.tsv
```
