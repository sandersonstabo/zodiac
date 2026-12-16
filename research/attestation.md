# What can a thirteen-letter reading actually say?

Under the two proposed AND wordings and the [word test](attestation-plan.md), the early letters yield exactly **two literal X strings** if at most one token has length one or two. Both need a change at the eighth letter. The [Lean equivalence](../src/Zodiac/Attestation/Classification.lean) covers all 599 allowed words, every segmentation and every edit in the test, including errors at a boundary. It holds with five and six links and both sign inventories. Both strings require ONE INCH AND A RADIAN at Y9–25. None works with the second wording.

| Raw X | Possible interpretation | Change at X8 |
| --- | --- | --- |
| OUTWERENEFTON | OUT WERE LEFT ON | N to L |
| OUTWERENESTON | OUT WERE REST ON | N to R |
| OUTWERENESTON | OUT WERE WEST ON | N to W |

The N is forced by the shared sign M at X8, X13 and Y10. Replacing it in the interpretation leaves the key and its other occurrences unchanged. It would be a mistake to count the three interpretations as three keys. These phrases are grammatically weak. They are useful because they give precise predictions for [the rest of Y](outside.md). A personal name or deliberate nonsense could fail this test altogether.

## Calibration on material we can read

Use the original spelling in the first 390 letters of Z408 and the 340 letters in reading order of Z340. Cut all 706 overlapping spans of length thirteen. Of these, 58 have both edges at provisional word boundaries. Forty of those avoid every flagged difference in the [correction list](../data/solutions/edits.tsv), and 18 cross at least one. The flags describe a proposed normalization. They do not establish whether each change was intentional.

Each cell gives exact matches followed by **additional** matches with one edit. Requiring few short words means at most one token of at most two letters within X.

| Vocabulary | Few short words | Unflagged whole, 40 | Flagged whole, 18 | All whole, 58 | Other cuts, 648 |
| --- | --- | ---: | ---: | ---: | ---: |
| Early | No | 19 + 13 | 0 + 7 | 19 + 20 | 27 + 149 |
| Early | Yes | 8 + 16 | 0 + 3 | 8 + 19 | 4 + 82 |
| English | No | 40 + 0 | 9 + 9 | 49 + 9 | 229 + 314 |
| English | Yes | 24 + 16 | 1 + 12 | 25 + 28 | 68 + 306 |
| Union | No | 40 + 0 | 9 + 9 | 49 + 9 | 233 + 317 |
| Union | Yes | 24 + 16 | 1 + 12 | 25 + 28 | 69 + 308 |

Strict early matching misses 50 of the 58 whole spans. Permitting one edit restores 19 but still misses 31. Unrestricted English restores all nine missing whole spans. It also accepts 543 of 648 internal cuts. A successful word split can be a poor guide to the true boundaries. This control measures coverage of known text, not the chance of identifying its letters among unknown alternatives. [Individual results](results/runs/attestation/passages.tsv) retain the chosen split and the flag.

## How many other X strings pass?

Start with [unique compatible X](conjunction.md) under observed inventories and five links. The damaged family counts X once even where several replacement letters work. A separate edit is permitted in X. The spelling of Y is fixed for each test.

| Wording | Few short words | All X | Early | English | Union |
| --- | --- | ---: | ---: | ---: | ---: |
| ONE INCH AND A RADIAN | No | 514,800 | 46 + 1,966 | 19,206 + 121,255 | 20,167 + 123,427 |
| ONE INCH AND A RADIAN | Yes | 514,800 | 0 + 2 | 488 + 25,397 | 498 + 26,081 |
| TWO RADI?NS AND AN INCH | No | 26,280 | 0 + 17 | 728 + 7,264 | 817 + 7,464 |
| TWO RADI?NS AND AN INCH | Yes | 26,280 | 0 + 0 | 0 + 152 | 0 + 152 |

For the early lexicon without the short-word cap, one high-scoring literal split is OVER IS IN I ME ON. The product of individual word probabilities does not ensure grammatical sense. English alone under the cap gives OF SIEGE NELSON among its exact matches. Such a split supplies no evidence of any individual's identity. The [coverage table](results/runs/attestation/coverage.tsv) also includes the sixth link, expanded inventories and the number of spelling choices. The [ranked rows](results/runs/attestation/ranked.tsv) retain one optimum per selected X. Only the formal result lists all readings under its particular conditions.

## Actual phrases in continuous writing

The [direct scan](../src/attestation/scan.cpp) starts with text rather than a projected key. It tests every 12-, 13- or 14-letter interval in 1,231 book training rows, 400 Brown training documents, seven early letters and the two solved passages. It considers the original 13 letters and the strings that can arise after one deletion, insertion, substitution or adjacent swap. Checking the two forced O positions before expanding an edit saves work. Document boundaries are never crossed.

Among **366,912,754** length-thirteen intervals, 18,908,197 have two word boundaries. No interval satisfies the projection literally. Across all three lengths, 56,801,001 of 1,100,738,262 have both boundaries. There are only [five distinct matching intervals](results/runs/attestation/matches.tsv), each recorded under both inventory choices. All five begin or end inside a word, all are in the book sample, and all require one edit, five links and the first phrase. The apparent LIVINGSTON examples include cuts through ABOUT LIVINGSTONES and GOSPORT LIVINGSTONE. No hit occurs in the early or solved writing. See [denominators by source and length](results/runs/attestation/spans.tsv). The cuts overlap, share spelling patterns, and often use words from the training material. Dividing the number of hits by these totals would not give a probability of a true reading.

## Inputs and reproduction

Use the [early token list](../data/vocabulary/early.txt) from the seven 1969 transcriptions listed in [the corpus loader](../src/infill/corpus.py). Keep spellings intact, join alphabetic letters in uppercase and omit one-letter tokens other than A and I. English includes Brown training types seen at least five times in the training books. The [type counts](results/runs/attestation/vocabulary.tsv) are 599 early, 31,010 English and 31,092 in their union. Vocabulary prices for reporting are negative log relative frequency within that lexicon. The mixture assigns equal weight to the two normalized distributions. Minimize edits first, then total price. No ranking threshold eliminates a feasible reading from the counts.

With the project inputs and CMake targets built, run

```sh
mkdir -p build/outputs/spacing
python3 -B -m src.spacing.vocabulary build/inputs > build/outputs/spacing/terms.tsv
PYTHONPATH=.:src/runs python3 -B src/runs/attestation.py data build/inputs build/attestation
OMP_NUM_THREADS=4 build/attestation_scan build/inputs build/attestation
OMP_NUM_THREADS=4 build/attestation_cover build/inputs build/outputs/spacing/terms.tsv build/attestation
```

The Lean proof checks the [literal candidate criteria](../src/Zodiac/Conjunction/Statements.lean), the [53 short edit patterns](../src/Zodiac/Attestation/Check.lean) and completeness of the word search under the stated assumptions. It takes the archived token list as input. The book scan, costs, control counts and historical choice of model are separate empirical work.
