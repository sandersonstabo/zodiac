# What conditioning on Z13 actually changes

**Seeing the sign pattern increases the odds of the two proposed trigrams in some language models. That increase is sensitive to how the preceding text is handled.** With four letters of memory after MY NAME IS, the most likely completion in every setting is ARMNOTONORMAN. The [check on the missing space](boundary.md) investigates why. This calculation admits arbitrary strings, so the score can reward adjacent fragments that have no coherent joint reading.

## Summing all short plaintexts

Use [the printed signs](../data/raw/z13.txt), one letter for each sign and the five distinct [inventory and cycle settings](emission.md). The [short plan](short-plan.md) specifies the marginalization. The [assignment theorem](../src/Zodiac/Marginal/Coverage.lean) gives 26⁸ = 208,827,064,576 different plaintexts under unconstrained substitution. Each sign occurs, so changing one of those eight letters changes a cell in the plaintext. Many assignments have zero weight under a particular inventory.

The three signs occurring once are in positions 2, 6 and 10. No language factor on at most four letters can include two of those positions. For each assignment to the other five signs the [algorithm](../src/emission/marginal.hpp) sums over the three open positions, treating equality of letters separately. This accounts for homophones and inventory limits. [Lean proves the sum identity](../src/Zodiac/Marginal/Three.lean) for arbitrary integer weights, with denominators cleared. When factors reach five letters, fix position 6 in the outer loop and sum over the remaining two. The tests compare both methods against enumeration over all eight signs on smaller alphabets. On the three-letter Brown run the two eliminations agree within 7 × 10⁻¹⁴ absolute error on all 4,440 reported values. The actual arithmetic uses floating point.

The [two most informative linked signs](emission.md) are A and M. A–M ends the short message. In the three-letter models, HE is the leading assignment to these two signs in every setting, with conditional weights of about 3–9%. At span five SE leads in nine of ten fits, peaking at 18.5%. At span four Brown gives three different winners depending on sign selection. These are probabilities within the model. The [solved-window tests](emission.md) show poor letter recovery.

## Before and after seeing the pattern

The [published proposal](https://zenodo.org/records/22818582) places NOT in 4–6 and MAN in 11–13. As a test of those six letters, require neither words nor spaces. The [plan](anchor-mass-plan.md) compares their probabilities before and after conditioning the same language process on Z13. A value of one leaves the probability unchanged. For the after-cue columns supply the letters of MYNAMEIS before the message, allowing the language model to retain only its last two, three or four letters. All five sign settings enter each range.

| Training and memory | Ratio, reset | Ratio, after cue | After cue, 10% observation error | After cue, up to one mismatch |
|---|---:|---:|---:|---:|
| Brown 2 | 0.23–0.77 | 0.22–0.75 | 0.22–0.78 | 0.25–1.07 |
| Books 2 | 0.21–0.67 | 0.20–0.69 | 0.20–0.74 | 0.26–1.25 |
| Brown 3 | 0.95–3.56 | 3.56–12.48 | 3.44–12.31 | 2.31–11.02 |
| Brown 4 | 0.81–2.63 | 6.76–17.47 | 6.44–17.02 | 3.71–16.62 |
| Books 4 | 0.80–2.46 | 3.62–9.95 | 3.61–10.42 | 3.69–16.12 |

[All contrasts](results/emission/anchored.tsv) use a 4 × 4 table of distances from the two trigrams. The tolerance column sums the probability of every string with at most one mismatch. The observation-error column instead lets each of six letters change independently with probability 0.10, choosing uniformly among its 25 alternatives. This is a sensitivity calculation for uncertain anchor letters. It does not cover missing letters or transpositions.

With four letters of memory and the cue, the prior chance is about two to three per million. After seeing the pattern it is about 10 to 35 per million. MAN on its own drops to 54–95% of its prior probability. The joint behavior comes from the two trigrams together. [Lean verifies](../src/Zodiac/Marginal/Reduction.lean) that combining partial histories at the same state preserves any final weighted sum. It also proves that an increase in one conditional score corresponds to an increase in the reciprocal comparison for positive denominators.

## How many other pairs do as well?

Use the [prespecified comparison](trigrams-plan.md) with 128 common Brown three-letter tokens in each of the two positions. There are 16,384 ordered pairs. Within each pair, the shared signs force all but two positions, so at most 676 completions remain. [The proof](../src/Zodiac/Marginal/Cue.lean) works for arbitrary triples of letters. The [independent program](../src/emission/trigrams.hpp) sums over those 676 fills, and sums the language probability over the four intervening letters without imposing any cipher constraints for the prior. The independent calculation agrees with the full distance table for the submitted pair in all 50 settings. The binary-alphabet test compares every pair and every fill with all 8,192 messages, including impossible readings.

| Training and memory | Rank by probability, reset | Rank by probability, after cue | Rank by probability gain, after cue |
|---|---:|---:|---:|
| Brown 2 | 811–1,378 | 575–959 | 2,426–3,975 |
| Books 2 | 732–1,243 | 508–852 | 2,655–4,260 |
| Brown 3 | 257–434 | 60–108 | 378–695 |
| Brown 4 | 248–404 | 37–69 | 134–327 |
| Books 4 | 183–321 | 46–98 | 250–580 |

If NOT is supplied, MAN ranks between first and third out of 128 by conditional probability in the longest models with the cue. Supplying MAN instead puts NOT between second and sixth. These are retrospective results. The sites, the trigrams and the choice to study them followed inspection of the cryptogram. Nothing in this calculation makes all 16,384 pairs equally plausible messages. See [ranks and winners](results/emission/trigrams.tsv) and [fill distributions](results/emission/alternatives.tsv).

## What the cue can change

Write the proposed outline as A?MNOTONO?MAN. The first four letters of a model with four-letter memory may use the preceding text. The later ones have already forgotten it. For any fixed choice of cell 2, changing the cue therefore multiplies all 26 choices at cell 10 by the same factor, even if an arbitrary additional weight is assigned to each complete key. [Lean proves the cross-product identity](../src/Zodiac/Marginal/Cue.lean) even for zero weights. The numerical comparisons check each positive row as well.

In Brown at span five the cue multiplies the raw weight of the pair and the pattern together by 6.31–6.53, that of the pattern by 0.87–1.09 and that of the unenciphered pair by 0.90. The analogous raw joint change with the books is 3.52–3.69. With the cue, the RR fill takes 24–29% of the conditional fill weight in Brown and 11–14% in books. The model can switch the leading hook letter after averaging over cell 2, even though the cue has no effect on its relative probabilities once cell 2 is given.

## Reproduction

Use the [project inputs](../data/sources.md) and the executables built by CMake. For a Brown span-three example run

```sh
build/emission_marginal brown 3 3
build/emission_marginal brown 3 2
build/emission_anchors brown 3 -
build/emission_anchors brown 3 MYNAMEIS
build/emission_trigrams brown 3 >build/trigrams/brown3.tsv 2>research/results/emission/fills-brown3.tsv
```

The first command produces short-brown3.tsv and the second checks it using a different elimination order. The two anchor commands produce anchors-brown3-reset.tsv and anchors-brown3-cue.tsv. Repeat the primary runs for books at spans three and five and Brown at spans four and five. Use two free variables at span five. With the five tables of trigram scores under build/trigrams and the remaining outputs under [results/emission](results/emission/) run

```sh
python3 -B src/emission/sensitivity.py research/results/emission anchors
python3 -B src/emission/order.py build/trigrams research/results/emission
```
