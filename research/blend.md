# Why did the writer adjustment fail?

The [first comparison](infill.md) got worse when the network predictions were multiplied by a writer-to-general likelihood ratio. **In 3,773 of the 4,299 losses on isolated letters, the new winner had under 1% support from the writer model itself and a boost greater than 100-fold.** A letter that the local model thought almost impossible could become the favorite when dividing by its even smaller original probability.

## Independent check

I followed the [comparison plan](blend-plan.md) after the input correction. For all three masking conditions, both lengths and both solved messages plus Brown, a [second implementation](../src/infill/blend.py) rebuilt local probabilities by taking the product of affected transitions. It reproduced the original top-one, top-five, whole-passage and log-loss totals to the tolerances in the code. See the [new results](results/blend/check.tsv). The 4,299 losses compare a right network answer with a wrong adjusted answer. Only 64 moved in the other direction.

[Lean](../src/Zodiac/Mixture/Statements.lean) shows that the size of the failure is unbounded in a two-letter example. If each expert puts probability 1 − ε on the right answer but the reference puts 1 − ε³ on it, the ratio adjustment gives it less than ε. The example works for every rational ε strictly between zero and one. It explains a mechanism. It does not estimate the real-world frequency of failures.

## Giving both models an equal vote

The step rule averages the two letter distributions at each guess. The path rule averages the probabilities of the entire string. Lean proves that updating the weights by the two models' probabilities of the prefix gives the latter score, including prefixes impossible for both. After n guesses, the path rule always keeps at least half of each model's probability for a reading. The corresponding lower bound for the step rule is one part in 2ⁿ. Both are valid probability bounds for every fixed fill order.

Loss is the negative natural logarithm of the probability assigned to the true hidden string divided by the number of concealed letters, pooled by source. Smaller values are better. The local source marked writer already blends 75% general and 25% writer transitions before conditioning. Opposite also includes 10% from the other solved cipher. It cannot be tested on Brown as an opposite solve.

| Model | 32 solved | 13 solved | 32 Brown | 32 solved letters first | 32 solved letters top five |
|---|---:|---:|---:|---:|---:|
| General local | 1.73527 | 1.77944 | 1.53974 | 48.04% | 81.22% |
| Writer local | 1.71182 | 1.76375 | 1.60186 | 48.82% | 81.08% |
| Network | 1.67390 | 1.82085 | 1.55231 | 50.01% | 82.34% |
| Path general | 1.62971 | 1.72271 | 1.46919 | 51.21% | 83.18% |
| Path writer | 1.62900 | 1.72681 | 1.50235 | 50.93% | 82.74% |
| Path opposite | 1.62879 | 1.72872 | — | 51.18% | 83.20% |
| Step general | 1.61014 | 1.72721 | 1.45612 | 52.07% | 83.60% |
| Step writer | 1.61140 | 1.72838 | 1.49327 | 52.16% | 83.25% |
| Step opposite | 1.61057 | 1.73011 | — | 52.63% | 83.47% |

The primary path comparison almost tied. Adding the writer data lowered loss from 1.59387 to 1.57797 on Z408 but raised it from 1.67136 to 1.68830 on Z340. The step rule got 73.68% right on single gaps using the writer and 72.89% without. On the same single gaps its writer version had worse log loss, 0.99198 versus 0.97849. Different measures favor different settings.

## Searching for actual strings

Both schemes kept 32 partial strings per model, using predicted characters throughout. The table counts solved-cipher passages. Five 13-letter firsts include three overlapping windows around BECAUSE IT IS SO. Every distinct correct first appears in the [training books](results/blend/recovered.tsv).

| Blend | 13 first / in list, of 706 | 32 first / in list, of 668 | Hidden letters correct at 32 | 32 winners passing early bound |
|---|---:|---:|---:|---:|
| Step general | 3 / 17 | 0 / 5 | 29.83% | 5 |
| Step writer | 4 / 19 | 0 / 5 | 30.67% | 2 |
| Step opposite | 5 / 18 | 0 / 5 | 30.99% | 2 |
| Path general | 3 / 14 | 0 / 3 | 28.93% | 12 |
| Path writer | 3 / 19 | 0 / 3 | 29.27% | 13 |
| Path opposite | 3 / 19 | 0 / 3 | 28.81% | 14 |

### When a narrow search gives the correct answer by accident

There were 53 correct firsts among [13,740 trials](results/blend/beam.tsv), including Brown, counting each setting separately. The [threshold check](results/blend/frontier.tsv) kept every branch still able to reach the recorded probability times exp(−0.0001). It recomputed letter probabilities using a separate local calculation and ordinary products. All 21 successes on the solved texts and 31 of the 32 Brown successes were still first.

The exception was Brown 32, test 629. The path writer search found the actual phrase containing BACK INTO THIS. A discarded branch with BACK WITH THIS was better under its own score. A separate check scoring one string at a time gave log probabilities −8.696403 and −8.603070 respectively. The gap is much larger than the rescoring tolerance. The two trials counted as 32-letter firsts in this setting therefore include only one confirmed first. The other settings had one each for general step and general path, and zero for writer step. At 13 letters, Brown gave 8, 7, 7 and 6 firsts respectively for step general, step writer, path general and path writer.

The search comparisons illustrate two different problems. A correct string can drop out of a narrow search, and a higher-scoring wrong string can drop out too. These models provide little support for naming a preferred complete Z13 or Z32 plaintext without additional constraints.

### Reproduction

Use the saved checkpoint and the [tables](infill.md#reproduction-and-correction) from the first comparison. The [Lean statements](../src/Zodiac/Mixture/Statements.lean) and [proofs](../src/Zodiac/Mixture/Retention.lean) concern rational-valued distributions. The numerical checks rely on finite precision.

```bash
d=build/outputs/infill
w=build/outputs/blend
mkdir -p "$w"
python -m src.infill.blend build/inputs "$d" > "$w/check.tsv"
python -m src.infill.mixture build/inputs "$d" > "$w/beam.tsv"
python -m src.infill.threshold build/inputs "$d" "$w/beam.tsv" > "$w/frontier.tsv"
awk -F'\t' '$8==1&&$1!="brown"&&$2==13{print $9}' "$w/beam.tsv" | sort -u | build/occurrences build/inputs > "$w/recovered.tsv"
```
