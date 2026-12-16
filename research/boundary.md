# Why keeping the last space matters

**The apparent agreement on the two R letters disappears when the known word boundary is used.** That change also improves four-letter continuation scores after IS on 96 of the 98 eligible held-out documents in each corpus model.

## Which training observations were counted?

In [the unspaced model](short.md), scoring the M in an initial ARM after the cue MY NAME IS uses four letters of memory. Those letters are ISAR. A passage containing HIS ARM generates that transition, as can a word such as DISARM. Such passages can boost the score of the wrong fragment.

The [token count](results/emission/tokens-brown.tsv) in the Brown training files finds 42 places where the preceding token ends in IS and the next three letters starting at a token boundary are ARM. Forty follow the exact word HIS, 41 have H immediately before the IS suffix, and zero follow the exact word IS. In [books](results/emission/tokens-books.tsv), 7,464 of 7,849 follow the word HIS and 112 follow the word IS. These counts allow ARM to run across more than one token. Requiring the next token itself to start with ARM gives 7,848 in books. In both collections **zero** examples of the four-letter continuation ARMN follow the whole word IS. The seven early letters contribute 22 usable starts after IS and no ARM continuations.

The [protocol](boundary-plan.md) changes only the initial four language factors. The implementation [checks the exact letter sequence](../src/emission/boundary.hpp) of every training and control document against the earlier model. It smooths counts at general token starts with eight times the reset probabilities, then smooths counts following IS with eight times the general token-start probabilities. Each corpus uses its own counts before mixing with the writer material.

## Held-out continuations

For each standalone IS with four more letters in the same document, hide the four letters. The cue column uses up to four preceding letters from the actual text. Start uses any token boundary and After IS uses that exact word. Table entries are mean negative natural logarithms of the probability of the hidden four letters. Lower is better.

| Evaluation | Training | Reset | Cue | Start | After IS |
|---|---|---:|---:|---:|---:|
| 1,917 held-out Brown cases | Brown | 9.175 | 8.433 | 8.056 | 7.484 |
| Same cases | Books | 9.211 | 8.483 | 8.153 | 7.523 |
| One Z340 case | Brown | 9.150 | 7.450 | 7.738 | 7.593 |
| Same case | Books | 8.966 | 7.167 | 7.615 | 8.025 |

Of 100 withheld Brown documents, 98 contain eligible tokens. Giving each of the 98 equal weight, the average improvement over the unspaced cue is 0.990 nats for Brown and 0.965 for books. The corresponding standard errors across document means are 0.046 and 0.037 nats. Both fits use the same test cases. [Z340](../data/solutions/z340.txt) supplies only one standalone IS and it favors the unspaced cue. [Z408](../data/solutions/z408.txt) has no token boundaries here. See the [Brown scores](results/emission/boundary-brown.tsv) and [book scores](results/emission/boundary-books.tsv). The extra prefix rows test A?MN after the specific cue and are excluded from the held-out calculations.

## Effect on the short message

The probability of ARMN following the cue drops from 16.31 per million to 0.186 per million in Brown and from 7.61 to 0.312 per million in books. The following table sums assignments to all eight signs and compares the six proposed letters with and without the Z13 pattern. Each range covers the five inventory and sign-choice fits.

| Training | Condition | Posterior divided by prior for NOT and MAN | Probability rank in 16,384 | Leading fill | Share given both trigrams |
|---|---|---:|---:|---|---:|
| Brown | Cue | 6.76–17.47 | 37–69 | RR | 24–29% |
| Brown | Start | 0.76–2.18 | 112–213 | LR | 16–18% |
| Brown | After IS | 2.96–8.86 | 60–114 | LR | 36–39% |
| Books | Cue | 3.62–9.95 | 46–98 | RR | 11–14% |
| Books | Start | 0.66–1.94 | 83–180 | IR | 13–15% |
| Books | After IS | 1.63–5.05 | 60–136 | SR | 17–20% |

The published IR fill now ranks seventh in Brown and sixth or seventh in books. With After IS, the previously favored RR has 0.70–0.89% of the conditional weight in Brown and 1.07–1.31% in books. The modest remaining gain for the two trigrams survives independent observation errors at 10%, with ratios of 2.91–8.84 and 1.72–5.49 respectively. [All distances](results/emission/word-anchored.tsv), [ranks](results/emission/word-trigrams.tsv) and [fills](results/emission/word-alternatives.tsv) are available. Letter probabilities alone still favor incomplete fragments. The [word-boundary experiment on the internal blocks](phrasing.md) addresses a stronger assumption.

## Reproduction

From the project directory, run these commands for Brown and again with books as the corpus. The raw pair tables are reproducible build outputs.

```sh
mkdir -p build/trigrams
build/emission_boundary brown >research/results/emission/boundary-brown.tsv 2>research/results/emission/tokens-brown.tsv
build/emission_anchors brown 5 start >research/results/emission/anchors-brown5-start.tsv
build/emission_anchors brown 5 after >research/results/emission/anchors-brown5-after.tsv
build/emission_trigrams brown 5 word >build/trigrams/word-brown5.tsv 2>research/results/emission/word-fills-brown5.tsv
```

Rebuild the summaries using

```sh
python3 -B src/emission/sensitivity.py research/results/emission word
python3 -B src/emission/order.py build/trigrams research/results/emission word
```
