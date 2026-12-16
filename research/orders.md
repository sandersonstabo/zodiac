# Does the reading order explain why the units fit so few words?

The first thirteen cells of the Z340 ending give a worse fit than printed Z13. A shift and a stride suggested by the longer messages improve the fit. Many random rearrangements do better on both measures. The extreme example comes from a random order that gives **I TOMORROW WILL** much of the weight. It shows how easily a search over reading orders can supply plausible fragments.

## Controlled comparison

I followed the [order plan](orders-plan.md) with the [writer word model](short-words.md). Rotation follows the ink on the page. We change only the order in which we read the decrypted Z13 letters. In each order the denominators cover 128,970,316,800 distinct short texts. Of these, 23,023,311,208 have a joint key with both unit words somewhere in Z32. This follows from [invariance in Lean](../src/Zodiac/Orders/Population.lean). Each text gets its [word and spelling weight](short-words.md) once even if many placements work.

For a group, first average the mass with and without the two units across its orders. Divide the two averages for the retained share. The last two columns give those averages relative to printed Z13. The primary test allows an optional spelling error and uses whole tokens.

| Reading orders | Count | Share retained | With units | Before units |
|---|---:|---:|---:|---:|
| Printed | 1 | 0.14801% | 1.000 | 1.000 |
| Z340 ending offsets | 22 | 0.38805% | 3.680 | 1.403 |
| All constant strides | 156 | 0.50101% | 6.755 | 1.995 |
| Random controls | 255 | 1.01337% | 10.626 | 1.552 |

The 156 include the printed order. Across the four rows there are 433 distinct strings of signs. Only one of the 255 shuffles clears the uniform 17.85% benchmark. Even the best retained shares of the ending offsets and constant strides fall below it, at 3.615% and 11.074%.

| Individual comparison | Retained | With units | Before units | Shuffles ≥ share | Shuffles ≥ mass with units |
|---|---:|---:|---:|---:|---:|
| Printed | 0.14801% | 1.000 | 1.000 | 244 | 229 |
| Ending, first offset | 0.10602% | 1.304 | 1.821 | 251 | 218 |
| Alignment, cell 7 moving by 1 | 1.20179% | 5.396 | 0.664 | 88 | 123 |
| Stride 19 mod 13, cell 1 moving by 6 | 1.13932% | 19.648 | 2.552 | 92 | 31 |

A selected winner is a poor guide to the original order. Among constant strides the best absolute mass with the units occurs at cell 7 moving by 7. The leading string OUTCOMEAMOUNT takes 18.3% of that mass. Twenty shuffles beat even this selected order on absolute mass. Among shuffles the best retained share occurs in number 106 at 24.44%. Its leading string ITOMORROWWILL takes 27.22% of the surviving mass. Number 238 has the largest absolute surviving mass, with WILLPEOPLEOFF taking 32.40% of it. These percentages measure concentration in a particular model. No grammatical or semantic check is built into the product of word weights.

## Sensitivity

| Treatment | Printed | Z340 ending | Constant strides | Random |
|---|---:|---:|---:|---:|
| Whole, optional spelling | 0.1480% | 0.3881% | 0.5010% | 1.0134% |
| Whole, literal | 0.0565% | 0.2904% | 0.3621% | 0.9322% |
| Clipped, optional spelling | 0.2727% | 0.5384% | 0.5588% | 0.7470% |
| Clipped, literal | 0.1908% | 0.4669% | 0.4575% | 0.6656% |

The printed share stays unusually low with both treatments of spelling and both boundary conventions. A name can behave quite differently from a string of common words. Other explanations include imperfect rotation, different keys, an inaccurate unit guess and language outside the seven training letters. None of the comparisons identifies a unique alternative explanation.

## Reproduction

The [C++ scorer](../src/short/orders.cpp) takes one sign string per line. The [route generator and independent checks](../src/short/orders.py) also verify the printed result against the earlier algorithm and check the weight and key of every leading text. I checked all 3,464 rows of the [local output](results/orders/writer.tsv). Four orders scored by both implementations of the inner loop gave identical results in all 32 rows.

```sh
python3 -m src.short.orders | OMP_NUM_THREADS=10 build/short_orders build/inputs build/outputs/spacing/terms.tsv writer > research/results/orders/writer.tsv
python3 -m src.short.orders research/results/orders/writer.tsv --baseline research/results/short/writer.tsv
```
