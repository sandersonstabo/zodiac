# How far can a selected spelling get?

In the [September proposal](https://zenodo.org/records/22818582), NOT at 4–6 and MAN at 11–13 put the same N on two different signs. The [one-sign rule](sparse.md) for Z13 never permits that. It is a model choice. Different signs can share a letter in the two solved ciphers.

Retain five of the six anchor letters, with the change allowed anywhere. A new reading can then have considerable support **among the repairs** while remaining very unlikely among all readings. In the first Brown fit the leading repair gets 13.25% of its class. The entire class takes about seven parts per million of the combined Z13 and Z32 distribution.

## What exactly is a repair?

Only position 4 or 13 can resolve the collision. Each of the two cases fixes five of the eight sign values. The other three take any distinct letters outside A, M, N, O and T. There are 2 × 21 × 20 × 19 = 15,960 readings. This measures distance from the six anchors alone. It can change several other positions of the proposed full reading.

[Lean checks the two possible sites](../src/Zodiac/Marginal/AnchorRepair.lean), [counts the readings](../src/Zodiac/Marginal/RepairCount.lean) and [proves recovery](../src/Zodiac/Marginal/Extension.lean) from the five shared values. Thus a complete set of five decoded letters from Z32 gives at most one reading in the class. The three signs that occur only in Z13 encode M, O and T. Each must miss all slots of that letter used by Z32.

## What drives a high rank?

Follow the [original test](repairs-plan.md) and [separate observations](ablation-plan.md). Use the repeated signs within both messages throughout. Observe the three early matches at Y positions 8–10, the two late matches at 27 and 29, all five matches or the full match and absence pattern. Here X denotes Z13 and Y denotes Z32. For each partial observation the unobserved labels are free to match. Before adding Y the weights are the language likelihoods for the full readings of X, normalized over all repairs.

| Reading | Prediction at 8–10 | Prediction at 27, 29 | X alone | Early | Late | All five | Full |
|---|---|---|---:|---:|---:|---:|---:|
| AIMGOTONORMAN | RAN | I, G | 1.48% | 2.66% | 7.80% | 12.41% | 13.25% |
| ALMYOTONORMAN | RAN | L, Y | 0.31% | 0.55% | 0.34% | 0.78% | 0.87% |

These are the Brown three-letter estimates with Z408 counts and .33 noise. The two rows must rise by the same ratio with only the early matches because their predictions coincide. The late pair is the main discriminator here. Given the first reading, the intervening Y letter is N with 95.09% ± .31 percentage points. This makes the very common sequence ING. Given the second reading, L fills the gap with 74.04% ± 1.90 points. The full [gap distributions](results/emission/gap.tsv) give 93.39–95.51% for ING across the 30 settings and 54.51–74.04% for LLY. The [unrestricted calculation](extension.md) also strongly predicts N given I and G.

The five-letter context Brown model prefers the second string. At reset with the same sign counts and noise, its within-class share goes from 8.30% to 23.81%. The first goes from 1.12% to 8.57%. In Books with five-letter context the first goes from 2.19% to 40.10% and the second from 0.86% to 4.51%. The numbers depend on what the language model rewards even when the predicates on the ciphertext are identical.

## Size of the class

For each language variant, use the unrestricted mass in [the extension table](results/emission/unrestricted.tsv) to normalize the [class likelihood](results/emission/decomposition.tsv). The proportion of the full distribution after adding Y equals the proportion before, multiplied by the likelihood ratio for the class divided by that for all readings. Ranges are over five inventory and noise settings.

| X model | Class before, ppm | Class after, ppm | Leader among repairs | Share among repairs |
|---|---:|---:|---|---:|
| Brown 3 | 7.71 | 7.06–7.53 | AIMGOTONORMAN | 9.64–13.25% |
| Books 3 | 8.04 | 7.10–8.03 | AIMGOTONORMAN | 8.87–12.68% |
| Brown 5 | 6.62 | 4.65–6.92 | ALMYOTONORMAN | 12.05–23.81% |
| Books 5 | 7.25 | 3.18–4.08 | AIMGOTONORMAN | 31.87–40.10% |
| Brown 5 after IS | 17.92 | 10.95–18.12 | ALMYOTONORMAN | 30.52–48.88% |
| Books 5 after IS | 17.12 | 6.63–8.83 | AIMGOTONORMAN | 21.40–26.24% |

The winner in each of the 30 runs is also the winner in each half of its samples, as recorded in the [ranks](results/emission/candidates.tsv). Reweighting the all-five run for the three absences agrees with the separate full run within 2.77 nominal standard errors in all cases. Neither test can tell us whether the anchor words were intended. RAN at 8–10 has under 0.5% support in every unrestricted fit. Using it to choose a reading after imposing NOT and MAN would count a consequence of the initial selection as a new clue. None of the generated strings identifies a person.

## Reproduction

The [program](../src/emission/repairs.cpp) uses a [weighted tree](../src/emission/stencil.hpp) of shared letters. A partial test [combines identical predictions](../src/emission/coarsening.hpp), then restores the prior proportions. The summary also uses the [unrestricted estimates](extension.md).

```sh
d=research/results/emission
mkdir -p build/stencils
for config in "brown 3 reset 9218845 1129107" "books 3 reset 4152784 5645219" "brown 5 reset 452314878 7126169" "books 5 reset 869238 1258547" "brown 5 after 17395456 8801672" "books 5 after 8467216 9152519"
do
  set -- $config
  name="$1$2-$3"
  build/emission_repairs "$1" "$2" "$3" 32768 96 "$4" "build/stencils/$name.tsv" >"$d/repairs-$name.tsv"
  seed=$5
  for scope in both early late
  do
    seed=$((seed+1))
    build/emission_repairs "$1" "$2" "$3" 16384 64 "$seed" "build/stencils/$scope-$name.tsv" "$scope" >"$d/$scope-$name.tsv"
  done
done
python3 -B src/emission/ablation.py build "$d"
```
