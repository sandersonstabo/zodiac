# Keeping the short reading while changing inventories

**Exactly 24 placements of two numbered plural units can occur in both historical models with the same Z13 reading.** The full Z32 strings can differ in a single letter in 21 of those placements. The other three need two differences. A highly similar pair is therefore easy to obtain without decoding either cipher.

Here X is Z13 and Y is Z32. The [plan](alternatives-plan.md) specifies the experiment. The [rotation model](projection.md) keeps one key across X and Y within each run, the signs of X distinct in value and the first five or six letters of X equal to Y starting at position 26. Preserve all repeats, but test a rotation on only the first occurrences of X and all of Y. The two historical inventories use the number of different signs per letter inferred from Z408 or Z340. They supply no sign translations.

For this test only, append RADIANS and INCHES even to ONE. The 29 allowed words are [listed in Lean](../src/Zodiac/Numbers/Statements.lean). The [grammatical comparison](grammar.md) changes this convention. The tests use both orders, with the two blocks disjoint. Positions in the tables start at one.

## What depends on using both inventories?

Each cell counts placements with at least one completion. The minimum column treats the pointwise minimum capacity as a single rotation period. The last column requires one key to satisfy both actual sets of periods. A cap alone can be smaller than the required period and still let a reading through in the minimum model.

| Absent letters | Links | 408 | 340 | Listed by both | Minimum | Same key for both |
|---|---:|---:|---:|---:|---:|---:|
| Excluded | 5 | 289 | 32 | 24 | 77 | 0 |
| Excluded | 6 | 285 | 32 | 24 | 74 | 0 |
| Given one slot | 5 | 326 | 88 | 78 | 173 | 0 |
| Given one slot | 6 | 322 | 88 | 78 | 169 | 0 |

Every common placement has a same-X witness. For the observed inventories [Alternatives.Joint](../src/Zodiac/Alternatives/Statements.lean) proves the result. With a slot for every absent letter, 74 of the 78 shared placements allow just one change. Four require two. The added case has SIX RADIANS at Y21 and FORTY INCHES at Y10. The [five-link](results/runs/alternatives/shared-1-5.tsv) and [six-link](results/runs/alternatives/shared-1-6.tsv) tables give verified examples.

There are 75,638 different short texts shared between inventories at five links and 28,589 at six. Padding increases those to 2,988,408 and 672,900. These [union counts](results/runs/alternatives/intersections.tsv) project each inventory onto eight sign choices, intersect the two projections within a placement, then take the union across placements with repeated readings counted once. They measure how many X strings can agree even when the Y strings differ by more than one letter.

## Which changes work?

[Alternatives.Near and Forties](../src/Zodiac/Alternatives/Classification.lean) classify the two minimum distances for the observed inventories. In all three distance-two cases, FORTY INCHES starts at Y10, and ONE, TWO or TEN followed by RADIANS starts at Y21. The distance-one placements split into twelve with FIVE INCHES at Y4, three with FIVE INCHES at Y8, five with ONE INCHES at Y8 and one with TWO INCHES at Y12.

The [Lean proof of the one-letter exchanges](../src/Zodiac/Exchanges/Classification.lean) classifies every placement, site and pair of letters for either width. There are 55 placement and site combinations, and 313 placement and outgoing-letter combinations. Taking allowed sites and letters within each placement gives exactly 969 records. In 570 of them the new letter is N, in 342 it is I and in 57 it is D. These are counts of kinds of changes, not probabilities. The [reversible exchange proof](../src/Zodiac/Exchanges/Balance.lean) establishes equal numbers of completions at every eligible site for a fixed placement and pair of letters.

The numerical totals below sum triples of X, early Y and late Y **by placement**. A text with two interpretations can contribute more than once. The code in [alternatives.py](../src/runs/alternatives.py) intersects the families of free signs and counts choices using remaining capacities. [Tests](../tests/runs/test_alternatives.py) compare it with independent direct enumeration on partially filled texts. The large totals are computed, while Lean certifies the catalogue and site symmetry for the unpadded case.

| Model | Placements | Records | Sum of triples |
|---|---:|---:|---:|
| [Observed, five](results/runs/alternatives/adjacent-0-5.tsv) | 21 | 969 | 155,315,802,564 |
| [Observed, six](results/runs/alternatives/adjacent-0-6.tsv) | 21 | 969 | 5,147,155,584 |
| [Padded, five](results/runs/alternatives/adjacent-1-5.tsv) | 74 | 5,091 | 22,567,937,768,503 |
| [Padded, six](results/runs/alternatives/adjacent-1-6.tsv) | 74 | 4,686 | 336,607,382,640 |

## What the language models recover

For every shared placement compare the [eight best full pairs](results/runs/alternatives/pairs.tsv) under each observed inventory. Use the two [word-boundary models](breaks.md) separately. Each model gives exactly two placements with a common X and a one-letter difference in Y among the two top-eight lists at width five. They are the same placements in both corpora. At width six neither corpus finds any such pair in the top eight.

Both hits use FIVE INCHES at Y4. Their shared short reading is `NOTBERECEITNC`. One illustrative early Y is `NOTFIVEINCHESVOONERADIANSNOTBESO`. The late partner changes Y3 from T to N. The string NOTBE looks promising until the surrounding text is restored. The same placement forces the N at the beginning and the N near the end of X. The repeated NOTBE is built into the five-link hypothesis. It supplies no independent confirmation.

The [comparison table](results/runs/alternatives/overlap.tsv) records Hamming distances in X and in the remaining Y letters. For example, across 24 placements with five links and 282 unsupplied Y positions, the top Brown pairs differ at 149 and the book pairs at 142. The language models do not independently recover a stable message.

## Reproduction

Run in the project directory with the [language inputs](breaks.md) and C++ scorer built. Every placements file gives full counts for each placement, including the single-inventory cases outside the intersection.

```sh
python3 -B src/runs/alternatives.py data build/alternatives
python3 -B src/runs/comparison.py prepare data build/alternatives
for corpus in brown books
do
  build/emission_phrases build/inputs build/alternatives/terms.tsv "$corpus" 5 edges 8 literal build/alternatives/breaks.tsv > "build/alternatives/$corpus.tsv"
done
python3 -B src/runs/comparison.py report data build/alternatives
```
