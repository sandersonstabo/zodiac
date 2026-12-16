# When the spaces are unknown

**In every one of the 668 long solved windows, a wrong completion scores higher than the literal truth.** This holds both with and without allowing a substituted letter. It uses an actual competing string in each case. No assumption about which completion is globally best is needed. The closest loss, in Z408 starting at position 126, still favors the wrong answer by a factor above 1.55 under both scores.

There is a positive result for spelling tolerance. It lowers the average loss assigned to the actual letters in Z408 and Z340, by different amounts. It raises that loss in the unrelated held-out Brown texts. The [plan](spacing-plan.md) fixed the word source, channel and primary comparison before this run. These are exploratory comparisons on overlapping passages already used for other experiments.

## Predicting the hidden letters

Loss in nats is the sum of negative log probabilities of each complete hidden string given all the visible letters, divided by the number of hidden letters. Lower is better. The search columns describe the strongest single segmentation, after combining equal fragments at the edges. Each pair of values lists the exact spelling model first and the version allowing a substitution second.

| Sample | Size | Passages | Loss | Hidden letters correct | Whole matches | Winners certified after summing |
|---|---:|---:|---:|---:|---:|---:|
| Z408 | 32 | 359 | 1.67943 / 1.59835 | 27.46% / 27.63% | 0 / 0 | 6 / 3 |
| Z340 | 32 | 309 | 1.79060 / 1.66082 | 24.84% / 25.27% | 0 / 0 | 2 / 0 |
| Both | 32 | 668 | 1.73084 / 1.62724 | 26.25% / 26.54% | 0 / 0 | 8 / 3 |
| Brown | 32 | 668 | 1.25486 / 1.26435 | 34.35% / 34.24% | 3 / 3 | 28 / 17 |
| Z408 | 13 | 378 | 1.81035 / 1.78064 | 17.33% / 17.30% | 2 / 2 | 18 / 9 |
| Z340 | 13 | 328 | 1.93537 / 1.83836 | 17.45% / 17.34% | 0 / 0 | 13 / 6 |
| Both | 13 | 706 | 1.86843 / 1.80746 | 17.39% / 17.32% | 2 / 2 | 31 / 15 |
| Brown | 13 | 706 | 1.53180 / 1.57369 | 21.21% / 21.09% | 6 / 6 | 51 / 31 |

The long solved loss of 1.62724 compares with [1.67390 for the network](infill.md), [1.62971 for the general path mixture and 1.61014 for the general step mixture](blend.md). The short solved loss of 1.80746 is worse than the general path mixture's 1.72271. The book-only model has no direct training on Brown. The earlier models use both. The [localization test](corrections.md) asks which spelling changes contribute to the result.

At 13 letters the two firsts come from adjacent windows around SOMETHING GIVES. Their global optimality under the summed score remains uncertain. At 32 letters the median ratio of the selected score to the truth is around 1.12 million in the exact version and 408,448 under spelling tolerance. The ratios compare individual strings. The proportional advantage on average log loss does not make this a reliable decoder.

## The arithmetic

The training split has 464,777 forms and 82,097,437 tokens, counting 26 added single-letter tokens to allow all strings. Let D be the number of tokens and L the number of letters, here 363,129,825. Pick a random starting letter in this distribution, finish its word and draw further whole words independently. Stop after n letters. This gives four types of segment.

- An internal segment must be a complete token.
- A segment touching only the left edge can be any word suffix.
- One touching only the right edge can be any prefix.
- One spanning the window can start anywhere in a word.

Each occurrence counts, including repeated occurrences within a token. A segment of length d and frequency c receives weight c times D raised to d − 1. Multiply weights for consecutive segments and add over splits. Every path has the same denominator L times D raised to n − 1. [Lean](../src/Zodiac/Spacing/Normalization.lean) proves this normalization for any token length histogram. The empty end of a completed window has unit weight.

Let A be the weight of readings agreeing on all visible letters. Let B be the weight of readings differing in exactly one visible letter. With h concealed letters the integer weight under the second channel is

```text
(25n + 25h) A + B
```

The additional common denominator is 50n. There are 25n ways of leaving the text unchanged in these units, 25h possible edits no observer could see, and just one way to correct any specific visible discrepancy. Revealing the full string sets h to zero. Divide its weight by the observation weight to get the conditional probability. The [channel proof](../src/Zodiac/Spacing/Channel.lean) verifies these counts over an alphabet of 26 letters.

To certify a candidate, keep its exact summed score and an upper bound for every different output. For a fixed first split, the competitor either has a different first segment or agrees there and differs later. Take the larger bound and then sum over first splits. [Lean](../src/Zodiac/Spacing/Certificate.lean) verifies these steps given valid local bounds. The concrete [C++ arithmetic](../src/spacing/counts.hpp) uses GMP integers. [Tests](../tests/spacing/solver.cpp) enumerate a small independent random-word process with every single replacement, clipped token and observation pattern through length four. The proof does not certify the raw corpus, program execution or the historical premises.

## The short messages

For the 19 proposed [unit masks](sign-errors.md) I recorded the [best single paths](results/spacing/targets.tsv) before applying the proposed key. All 38 fail the minimum-correction key test. None passed the upper bound for the unrestricted summed score. This is a check on the unconstrained results. It does not eliminate the remaining constrained readings.

## Reproduction

Use the [book inputs](reversal.md#reproduction) and [masked passage setup](infill.md#reproduction-and-correction). The [control table](results/spacing/controls.tsv) records integer weights for the truth, observed mask, selected answer, upper bound for rivals and selected path. Only log conversion uses floating point. Training checks the normalized letters of each book against its original unspaced line.

```bash
d=build/outputs/spacing
mkdir -p "$d"
cmake --build build --target spacing test_spacing
build/test_spacing
python -m src.spacing.trials build/inputs | build/spacing build/inputs > "$d/controls.tsv"
python -m src.spacing.targets | build/spacing build/inputs | python -m src.spacing.targets --results > "$d/targets.tsv"
```
