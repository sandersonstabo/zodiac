# Adding period vocabulary to the word search

Accounting for a spelling error improves the score of the true hidden letters in both solved messages, across all three vocabularies. Word choice matters too. The [writer mixture](results/spacing/writer/) has the lowest loss here. Even that model gives a higher score to a wrong reading in **all 668 long windows**. The observations overlap and the same texts guided earlier model choices.

## Average loss per unknown letter

Each pair gives literal spelling first, followed by the model allowing one substitution. Loss is in natural log units. Smaller values put more probability on the actual hidden letters given the visible letters. The [plan](vocabulary-plan.md) and [word model](spacing.md) describe the split and the noise charge.

| Passage sample | [Books](results/spacing/) | [Contemporary](results/spacing/contemporary/) | [Writer](results/spacing/writer/) |
|---|---:|---:|---:|
| Z408, 32 | 1.67943 / 1.59835 | 1.69040 / 1.60441 | 1.61228 / 1.52451 |
| Z340, 32 | 1.79060 / 1.66082 | 1.77374 / 1.66086 | 1.75346 / 1.63578 |
| Both, 32 | 1.73084 / 1.62724 | 1.72894 / 1.63052 | 1.67757 / 1.57597 |
| Held-out Brown, 32 | 1.25486 / 1.26435 | 1.21247 / 1.22747 | 1.23553 / 1.24988 |
| Both, 13 | 1.86843 / 1.80746 | 1.86765 / 1.81196 | 1.81401 / 1.75538 |
| Held-out Brown, 13 | 1.53180 / 1.57369 | 1.50293 / 1.54776 | 1.53201 / 1.57524 |

Brown gets worse each time the substitution option is enabled. At 32 letters the smallest wrong-to-true score ratio across the solved windows is about 1.55 for books, 1.83 for contemporary and 2.21 for writer, with either spelling rule. For the [19 placements](sign-errors.md), none of the 38 unrestricted word paths in any vocabulary respects the key. The [joint comparison](boxed-plan.md) imposes that condition before searching.

## Which corrections change?

In the 32-letter windows, all three models place 16 of the 20 listed sites in the highest tenth of their own cipher. Among those 16, the most likely different letter agrees with the list 12, 12 and 13 times, in table order. Counting all 730 sites, a replacement beats leaving the text unchanged 22, 20 and 23 times respectively. Of those decisions 10, 10 and 11 match the list. The [sign check](sign-check.md) tests whether these changes fit another feature of the transcription.

Z340 provides a useful warning. The consecutive alternatives just around TV SHOW are E to A, T to I and V to O. The weights of each replacement divided by its unchanged weight, including the substitution charge, are as follows.

| Position | Books | Contemporary | Writer |
|---|---:|---:|---:|
| 59 | 1.064 | 0.00519 | 0.01752 |
| 60 | 3.928 | 0.01729 | 0.01896 |
| 61 | 797.62 | 4.35 | 6.07 |

TV has zero occurrences as a book token, 31 in Brown training and zero in the seven early letters. Adding the contemporary sample removes two false suggestions and greatly reduces the odds of the third. Other word frequencies change too, so the effect cannot be attributed entirely to that one token. The three alternatives are evaluated separately. The [same six proposals](corrections.md) favor a change across all three models, five of nine short readings and one of five long readings. A high ratio alone cannot validate a proposed solution.

## Reproduction

Training uses 82,097,411 book tokens and one extra occurrence of each single-letter token, 804,289 Brown tokens and 1,900 tokens from seven early letters. Brown training reassembles to 3,794,543 letters and the early texts to 7,362. The [count mixer](../src/spacing/vocabulary.hpp) uses integer arithmetic for 80% books and 20% Brown. The writer mixture uses 75% of that distribution and 25% early letters. The proportions apply to complete token draws. A randomly cut window begins within a word selected in proportion to its length.

After preparing the [inputs](methods.md), run `python3 -m src.spacing.vocabulary build/inputs >build/outputs/spacing/terms.tsv`. Repeat the commands in [spacing](spacing.md) and [corrections](corrections.md), adding `build/outputs/spacing/terms.tsv` after `build/inputs` in both C++ programs. Append the further argument `writer` for the final column. Use a separate destination for each model. Repeating the original commands without either argument reproduced the original controls, raw revisions, sites, windows and targets byte for byte.
