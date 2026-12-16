# Trading four of the five links

In a [comparison on the target](orderings.md), exchanging the outer two shared labels in Z32 and the third with the fourth gave one consistent improvement. This changes `[AMEz` to `zAEM[`. The [follow-up design](exchanges-plan.md) freezes that specific order, 52431, and also considers all 15 ways to exchange two disjoint pairs of labels. This experiment concerns the shared key, separate from [moving a particular sign](neighbor-plan.md).

In [solved controls](recovery.md), the **actual links give better mean predictions of the five hidden letters** than that particular alternative in all eight settings. Yet the joint probability of the observed sign pattern prefers the actual links only **25 to 33 times in 55**. In particular, the probability of observing two ciphertexts is a poor witness to the identity of a specific link.

## One partner per short start

Positive gains favor the actual mapping. The main columns give the difference in the squared probability loss on the shared signs, averaged first across signs, then across 55 starts. The fixed sign is the second common sign in order of first appearance in the long fragment. The prediction for it can change when the other assignments change. The mean of 15 includes the selected order. In the accuracy column each point is one percentage point over the 275 letters. The last column counts the starts where the correct mapping gives a higher probability of the two sign patterns together.

| Inventory | Language | All five | Four moved | Fixed | Mean of 15 | Accuracy gain | Pattern wins |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Borrowed | Brown 3 | .0210 | .0159 | .0415 | .0185 | 4.73 | 30 |
| Borrowed | Books 3 | .0193 | .0161 | .0319 | .0151 | 4.00 | 31 |
| Borrowed | Brown 5 | .0309 | .0303 | .0333 | .0281 | 1.45 | 31 |
| Borrowed | Books 5 | .0510 | .0485 | .0609 | .0375 | 7.64 | 25 |
| Own | Brown 3 | .0206 | .0210 | .0190 | .0272 | 0.73 | 29 |
| Own | Books 3 | .0193 | .0187 | .0219 | .0254 | 3.64 | 30 |
| Own | Brown 5 | .0307 | .0306 | .0310 | .0440 | 2.18 | 29 |
| Own | Books 5 | .0366 | .0376 | .0325 | .0454 | 4.73 | 33 |

Of the 120 comparisons of mean loss (15 alternatives in each setting), the only two favoring a wrong assignment both use 43215 with a borrowed inventory and span 5. The absolute accuracy of the actual mapping ranges from 14.18% to 24.36%. These are overlapping windows with common source material. Counts across settings are descriptive.

## Closest matches to the target

There are 32 exact pairs and only seven distinct starts in them. Give each start equal weight after averaging its partners. Here the direction **reverses in all four borrowed cases**. The loss differences for 52431 in table order are −.0040, −.0019, −.0143 and −.0013. With the original inventory they are +.0100, +.0125, +.0130 and +.0015. This small subset gives little reason to treat 52431 itself as an implausible competitor. The true inventory of the short unsolved ciphers is unknown.

## Numerical check

Every case has a new simulation of the unchanged order, independent of the [rotation experiment](recovery.md). Comparing the repeats gives mean loss differences of −.0030 to +.0112, and mean absolute log probability differences of .038 to .128. The differences for 52431 are larger in the main sample, with mean absolute log differences of .395 to .572. The tiny gains in the closest matches merit caution. Even in the larger sample, positive accuracy differences in the repeated runs reach 3.27 percentage points. The mean squared probability loss is the primary measure because small perturbations can change a modal prediction.

For each row of the table, run `build/emission_recovery CORPUS SPAN 16384 24 SEED 0 exchanges` in the project directory. The four corpus and span settings use seeds 1271399, 294871, 818607 and 358923 respectively. Each run includes both inventories and saves 20,480 predictions. The [analysis](../src/emission/exchanges.py) also needs the raw unaltered rotation controls. Use `python3 -B src/emission/exchanges.py research/results/emission` to regenerate the [by-start comparisons](results/emission/exchanged-starts.tsv) and [summary](results/emission/exchanges.tsv). The `repeat` rows compare two simulations of the same assignment. The `mean` rows average within a case across the 15 exchanges before counting positive starts. The shares in `log_win` and `win` average pairwise wins. `decisive` means the true log score exceeds the other by twice the combined estimated simulation error, a diagnostic of computation only.
