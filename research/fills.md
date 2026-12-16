# How well can we restore two missing letters?

Hide cells 2 and 10 of each 13-letter excerpt. This tests the same gaps left by the [short anchors](anchors.md) in A?MNOTONO?MAN. Give the model the other eleven letters exactly as they appear in the reading. [The plan](fills-plan.md) sets the error probabilities in advance. The [comparison](results/fills/comparison.tsv) uses all 676 fills for each model. No candidate name is required.

## Solved texts as controls

The 378 Z408 and 328 Z340 excerpts overlap. The table uses a random starting letter within a word, permits a partial last token, and mixes 75% of book word frequency with 25% from seven 1969 letters. Log loss is the mean negative natural logarithm of the probability assigned to the **actual pair of hidden letters**, given the rest. Lower is better.

| Spelling model | First | Top five | Top twenty | Loss | First in windows crossing documented edits |
|---|---:|---:|---:|---:|---:|
| Literal | 295 | 523 | 642 | 2.489 | 89 / 307 |
| 30% one substitution | 303 | 536 | 652 | 2.176 | 98 / 307 |
| 30% mixed changes | 302 | 535 | 653 | 2.178 | 95 / 307 |

[Full controls](results/fills/controls.tsv) include 3,328 phrases from 13 held-out books. The substitution model helped most on solved excerpts overlapping a [possible edit](../data/solutions/edits.tsv). Elsewhere it lost one first place. While this supports allowing imperfect spelling, the curated overlaps and repeated passages do not establish an error rate. A change can reflect spelling, a cipher error or a disputed transcription.

## What wins, and why it is weak evidence

The [fill table](results/fills/fills.tsv) shows IF first in all six writer variants and RF in all six book variants. The earlier IR proposal ranks second or third with the writer mixture and fifth through seventh with books. In every run IF leads when limited to the [48 fills](turns.md) accessible with four skips. With a three-skip limit the leaders are II or RI, and the entire 22-fill set has less than 0.32% of the model mass.

Look at the underlying words. IF can split into AIM NOT ON OF MAN. IR can split into AIM NO TO NORMAN. A frequent token on either side of a split can raise an incoherent reading. The [next test](phrasing.md) fixes both proposed words as whole words, a stronger assumption than using NOT and MAN as letter sequences.

## Reproduction

Use the [same training partitions](spacing.md). The intermediate TSV contains text excerpts and stays under build.

```sh
OPENBLAS_NUM_THREADS=1 build/neural/bin/python -m src.fills.trials build/inputs build/fills
OMP_NUM_THREADS=8 build/fill_rank build/inputs build/fills/writer.txt < build/fills/samples.tsv > build/fills/rank.tsv
python3 -m src.fills.analysis build/fills/rank.tsv research/results/fills
```
