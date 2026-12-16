# Does a common key predict the observed signs?

**The clearest result favors reading the two short messages as printed. Evidence for sharing a key is modest.** In the first two three-letter language models, the probability of observing this particular pattern of repeats and cross-message matches in printed order is about twice as large under one key as under separate keys. That factor by itself cannot identify either plaintext.

The [design](emission-plan.md) specifies five routes and a check against hidden pieces of Z408 and Z340. The two main controls below use only the solved ciphers. No bank of proposed Z13 or Z32 answers enters the score.

## A sign model

Each plaintext letter has a fixed number of places around a circle, using the counts of homophones in one solved key. Every unused alphabet letter receives one slot so that all 26 plaintext letters have support. The resulting hypothetical inventories have 57 and 68 slots. Sign names are assigned uniformly to the slots. This assumes exchangeability even though there may be preferences for particular shapes. The hypothetical inventories need not coincide with the real ones.

The first occurrence of a letter starts at an independent uniform position in each message. At each subsequent occurrence the writer follows the circle with probability 1−e and picks a uniform position with probability e. A uniform draw may also advance one place. An error parameter of 0.33 does not imply that 33% of the observed transitions violate the order. The language probabilities are the [earlier smoothed mixture](validation.md), reset for each message.

The [fit](results/emission/calibration.tsv) integrates over all circular orders and searches rates 0.01 through 1.00 by hundredths. The input is the literal decoded letters, including spelling and transcription irregularities, with the last 18 signs of Z408 set aside. Each row reports the best rate and the increase in natural log likelihood over uniform independent choice.

| Input | Rate | Gain |
|---|---:|---:|
| Z408 first 136 | 0.13 | 70.13 |
| Z408 second 136 | 0.13 | 76.78 |
| Z408 next 118 | 0.81 | 1.29 |
| Z408 first 390 together | 0.33 | 139.12 |
| Z340 decoded order | 0.85 | 1.94 |
| Z340 printed order | 0.66 | 21.69 |

The deterioration in Z408 and a stronger printed-order fit for Z340 are reasons to avoid imposing one unbroken cycle. [Oranchak, Blake and Van Eycke, section 3](https://arxiv.org/abs/2403.17350) also discuss weaker cycling in Z340 and the possibility of horizontal sign assignment. These fits depend on the assumed noise model.

## What is being compared?

Let (M)ₖ denote M falling k. There are 8 different signs in Z13, 29 in Z32 and 32 in the pair. Let X, Y and J denote probabilities of the unlabelled repetition patterns of Z13 alone, Z32 alone and the full pair. J includes five matched signs and the absence of any further match. With M named slots, the common-key probability of the actual labelled pair is J divided by (M)₃₂. The separate-key probability is X times Y divided by (M)₈(M)₂₉. The likelihood ratio is

    J / (X Y) × (M)₈ / (M−29)₃.

This correction matters. Under the separate-key model the chance of exactly five shared labels, irrespective of which five, is 23.54% for M = 57 and 14.68% for M = 68. There are C(8,5)(29)₅ possible alignments of five signs. With a different sign repertoire or preferences for reusing particular symbols the figures would change.

[Lean counts the labelings](../src/Zodiac/Emission/Counts.lean) and checks that the ratio is one for independent equiprobable slots. It also proves the [probability partition](../src/Zodiac/Emission/Law.lean), [order exchange](../src/Zodiac/Emission/Commutation.lean) and [simultaneous reversal symmetry](../src/Zodiac/Emission/Reversal.lean) of the sign model. Reversal requires a prior giving inverse cycles equal weight. Reading direction can still matter in the language model. The proofs do not certify the empirical priors, the historical actions or the floating-point estimates.

## Can it find the right route on solved material?

In each solved cipher take 64 pairs of nonoverlapping literal windows, 13 and 32 signs long, with five distinct signs shared. Windows are selected at the centers of equal bins in start-position order. For each pair plant all five [reading rules](diagonal.md) by reversing their permutations, then compare the five candidate rules. The short message is unpermuted for the long-only and left-three rules. The other rules are printed, native both, and projection of the first Z340 block. Each fit uses eight independent groups of 4,096 particles. The table gives first-place counts out of 320 per column. The repeated windows and five placements of each pair are dependent.

| Source | Counts learned from | Cycle in text order | Independent signs | Cycle on page |
|---|---|---:|---:|---:|
| Z408 | Z408 | 139 | 115 | 109 |
| Z408 | Z340 | 118 | 115 | 113 |
| Z340 | Z408 | 114 | 145 | 136 |
| Z340 | Z340 | 135 | 146 | 140 |

An equal random choice gives 64 in expectation. [Randomizing the five links](results/emission/shuffle.tsv) while retaining both internal repetition patterns lowers first-place counts in every setting. For the two cross-cipher fits in the text-order column they fall from 118 to 80 and from 114 to 109. Some discrimination survives the shuffle, particularly for Z340. These are tests of the estimator and the proposed route families on particular pieces of solved text. The simulated encipherments do not tell us how the short messages were actually produced. See the [per-case scores](results/emission/control.tsv) and [aggregate diagnostics](results/emission/recovery.tsv).

## Can it recover the letters?

Give the solver the correct reading order. With 20 batches of 16,384 particles, take the most probable letter per common sign. With the fitted rates, the cross-cipher models recover just 34/320 letters on Z408 and 23/320 on Z340. Average winning probabilities are about 20% and 21%, well above the observed accuracies. With inventory and rate taken from the same solved cipher they recover 40/320 and 76/320. Even the best of eight settings recovers 85/320 letters. No setting recovers all five top choices on a single pair. These [raw results](results/emission/predict-brown3.tsv) rule out reading the most frequent inferred letters as a reliable decryption.

## The actual two messages

For the Brown blend at span three the following table gives the common-key likelihood ratio in printed order. The second estimate uses a [separate fit to each message](merge-plan.md) and matches their posterior assignments. It includes every required absence of a match. Parentheses give one Monte Carlo standard error on that second ratio, without model uncertainty.

| Capacity | Sign-selection rate | Direct | Separate fits |
|---|---:|---:|---:|
| Z408 | 0.33 | 2.05 | 1.94 (0.07) |
| Z408 | 1.00 | 2.04 | 2.07 (0.07) |
| Z340 | 0.85 | 2.20 | 2.25 (0.12) |
| Z340 | 1.00 | 2.21 | 2.23 (0.08) |
| Z340 | 0.66 | 2.00 | 1.88 (0.05) |

In printed order the page and text schedules at 0.33 describe the same probability. Separate random estimates need not be identical. The second corpus gives direct ratios of 1.82–2.21 and separate fits of 1.91–2.26. Both corpora include the same early-letter component.

All twelve direct three-letter settings put printed order first among the five alternatives. Under a common key its share of the summed likelihoods ranges from 29% to 53%. Under separate keys the range is 21% to 33%. These are relative weights within five choices, which include closely related routes. Many other choices are possible. Some estimates with longer context differ by over three estimated standard errors between the two orders of processing the messages. The [direct values](results/emission/summary.tsv) include both block halves, the largest single contribution, the order check and the larger independent four-letter rerun labelled brown4b. The [independent values](results/emission/merged.tsv) include sensitivity to omitting one group.

The [diagonal comparison](insertion.md) tests a different way to score the page during search. The [single-sign model](sparse.md) allows the short message to use a restricted set of signs. That change permits [summing over every short reading](extension.md) and checking how much probability remains for [one-letter changes to the NOT and MAN clues](repair-class.md).

## Where the evidence comes from

The [subset experiment](links-plan.md) retains the two internal repetition patterns. It asks for only the listed matches across messages, leaving all other possible coincidences open. The [results](results/emission/subsets.tsv) cover all 32 subsets under both three-letter language models. Across the ten distinct settings the largest predictor among the two preselected short spacings is A–M, adjacent in that order in each message.

| Required cross-message links | Common versus separate |
|---|---:|
| An individual sign | 1.07–1.18 |
| A and M | 2.16–2.69 |
| E and crosshair | 1.44–1.61 |
| Hook and crosshair | 1.17–1.21 |
| All except hook | 3.09–4.19 |
| All five, further links allowed | 2.99–4.04 |

For these same ten settings, requiring the remaining three private Z13 signs to miss all Z32 signs multiplies the five-link ratios by about 0.49–0.69 in the independent fit. An analysis counting only agreements would overstate the case for a common key. This also explains why the two conspicuous spacings can look promising without producing a strong full match.

The [alignment proof](../src/Zodiac/Emission/Alignment.lean) shows that there is exactly one permitted phase offset on an anchored wheel if and only if every relative gap agrees. The [product proof](../src/Zodiac/Emission/Product.lean) handles unanchored wheels and private signs, then multiplies the counts across an arbitrary list of wheels.

## Reproduction

The relevant executables build through the project's CMake configuration. From the project directory with the [language inputs](../data/sources.md) prepared, the main runs are

```sh
build/emission_calibration
build/emission_measure control brown 3 64 4096 8 747255
build/emission_measure shuffle brown 3 64 4096 8 456783
build/emission_predict brown 3 64 16384 20 8524167
build/emission_target brown 3 32768 128 731158
build/emission_target books 3 32768 128 933734
build/emission_target brown 4 32768 128 1073852
build/emission_target brown 4 65536 176 35483768
build/emission_target brown 5 32768 192 855732
build/emission_target books 5 32768 192 896820
build/emission_links brown 3 16384 12 48 625434231
build/emission_links books 3 16384 12 48 72124361
build/emission_merge brown 3 printed 16384 12 48 3972263
build/emission_merge books 3 printed 16384 12 48 4453724
build/emission_merge brown 4 printed 16384 12 48 4218766
build/emission_merge brown 4 all 16384 12 48 3753623
build/emission_merge brown 5 all 16384 12 64 7152836
build/emission_merge books 5 all 16384 12 64 7432523
python3 -B src/emission/report.py research/results/emission brown3 books3 brown4 brown4b brown5 books5
python3 -B src/emission/compare.py research/results/emission brown3 books3 brown4 brown4b brown5 books5
```

The C++ commands write tables to standard output. The Python commands regenerate summaries from [the saved tables](results/emission/). The [tests](../tests/emission/) include full enumeration over short histories, small alphabets and all slot masks through capacity seven.
