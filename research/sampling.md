# How well does sampling estimate the shared-key score?

The [direct computation](linkage.md) covers models with a context of one or two letters. Longer contexts would help distinguish fluent expressions from letter combinations that happen to be common in pairs. This is a test of whether sampling the long message is precise enough to rank the proposed links.

In each case, sum the short-message weights over its unobserved values first. Sample the long message letter by letter. Use its conditional language probability at each fresh sign. At a repeat, force the previous value and multiply the weight by its conditional probability divided by its prior. For each weighted sample, evaluate all 2,730 placements. Divide the accumulated weight for each placement by the accumulated weight before applying the short-message factor.

The guided version sometimes draws values from the short projection in advance. It uses the ordinary proposal 40% of the time, forces the two special signs 15%, forces all five in their observed positions 5%, and forces the five in a uniformly chosen placement 40%. Divide by the likelihood ratio of the **entire** mixture to the ordinary proposal. The mixture retains full support. The [rational identity](proofs.md) for importance weights says nothing about the error after a finite number of draws.

## Main diagnostic

Each sampled row uses 24 million draws in 24 batches. Ranks run from 1 to 2,730. The diagonal column is the part of the ratio from all five signs taking the same letter. The last column limits the numerator to assignments with four or five distinct letters. Values rounded for display.

| Model | Method | Ratio | Rank | Diagonal | Rank with ≥4 letters |
| --- | --- | ---: | ---: | ---: | ---: |
| Brown, span 3 | Direct sum | 2.10159 | 41 | 0.10038 | 14 |
| Brown, span 3 | Ordinary | 2.00221 | 15 | 0.0000011 | 14 |
| Brown, span 3 | Guided | 2.75458 | 16 | 0.78402 | 16 |
| Brown, span 5 | Ordinary | 1.77990 | 39 | 0.0000002 | 35 |
| Brown, span 5 | Guided | 2.68892 | 69 | 0.45596 | 17 |
| Books, span 5 | Ordinary | 2.95888 | 41 | <0.0000001 | 897 |
| Books, span 5 | Guided | 335.54226 | 292 | 315.48788 | 388 |

The two span-3 samplers put the observed placement almost side by side and both miss the direct rank by at least 25 places. The ordinary sampler misses almost all of a known contribution. The guided sampler overestimates it almost eightfold. Under the books model, 94% of the guided score comes from just the diagonal. Removing low-diversity assignments improves agreement with the reference in Brown at span 3, but leaves disagreement at span 5.

This rules out using these sampling runs as evidence for a longer-context reading. A better method must handle rare assignments and also be checked against a full sum. The observed placement and competition share random draws. Counting a narrow batch spread for one placement does not account for unseen high-weight draws or errors in competitor scores.

## Reproduction

Use the [input setup](methods.md). The [saved rows](results/linkage/sampling.tsv) include every batch and the pooled estimate for the observed placement. A batch value of −1 denotes the pool. The source of the calculations is [sampling.hpp](../src/linkage/sampling.hpp).

```sh
export OMP_NUM_THREADS=3
build/sampling build/inputs brown 3 0 0 12 100000 79871013
for model in 'brown 3' 'brown 5' 'books 5'
do
  build/sampling build/inputs $model 0 0 24 1000000 78342017
  build/sampling build/inputs $model 0 0 24 1000000 78342017 --plain
done
```

The first command is the smaller guided pilot. The 24-batch guided span-3 run has suffix `-24`. Runs at span 5 have explicit method suffixes.
