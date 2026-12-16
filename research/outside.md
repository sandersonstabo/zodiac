# Do the remaining fifteen letters form words?

The two literal short strings from the [early vocabulary test](attestation.md) force an opening of eight unsupplied letters and a closing of seven around ONE INCH AND A RADIAN. With the five or six proposed links, **no opening splits into words of the early letters**. The result holds even with arbitrarily many short tokens on either side. A second, independent edit outside the supplied phrase rescues a few extensions only after adding one sign for absent letters. The [plan](outside-plan.md) fixes these tests.

## What forces a failure?

1. Y1 and Y26 are the same sign C. The assumed run puts O there. The repeat consumes four O positions in Y1–25, with exactly one in ONE INCH AND A RADIAN. The opening must contain three.
2. Y6 is the same sign as Y14, so it is C. Y8 is X10, hence F or S. Neither O????C?F nor O????C?S has a split with three O letters in the early lexicon. This uses a superset of feasible openings.
3. The ending must begin OUTWE. The only possible full early-word splits have OUT followed by WEAR, WEEK, WELL, WENT, WERE or WEST. Because Y2 repeats at Y32, the two historical counts for the last letter must agree. That leaves WELL and, under expanded counts, WEEK. A sixth link would force R at Y31 and rules both out.
4. With WELL, Y2 becomes L. Even allowing one edit of the opening does not give words with the required raw letter counts. With WEEK, Y2 becomes K and some openings do work. The cycle counts always refer to the raw, unedited letters.

The [opening and ending proofs](../src/Zodiac/Outside/Closing.lean), [extra edit proof](../src/Zodiac/Outside/Extra.lean) and [converse](../src/Zodiac/Outside/Survival.lean) give these implications and full witnesses. For instance, OKBOYCOF can be read as OK BOY OF by dropping C. OKBLOCOS can be read as OK BLOCKS by replacing O with K. The unedited ending is OUT WEEK. These examples certify existence. They read poorly as a message.

## Exhaustive extension counts

F and S label the two raw X readings by their tenth letter. Each row counts distinct Y under a fixed X and setting. Entries overlap between settings. The edit already needed to interpret X is separate from the edit allowances in this table.

| X10 | Counts | Links | Extensions | Exact closing | ≤1 extra overall | ≤1 per side | Exact both, union vocabulary |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| F | Observed | 5 | 82,270 | 132 | 0 | 65 | 7 |
| F | Observed | 6 | 6,288 | 0 | 0 | 10 | 0 |
| S | Observed | 5 | 112,512 | 144 | 0 | 18 | 40 |
| S | Observed | 6 | 8,034 | 0 | 0 | 3 | 2 |
| F | Expanded | 5 | 430,810 | 1,662 | 83 | 1,327 | 115 |
| F | Expanded | 6 | 24,678 | 0 | 0 | 77 | 0 |
| S | Expanded | 5 | 535,572 | 1,866 | 41 | 688 | 159 |
| S | Expanded | 6 | 29,064 | 0 | 0 | 37 | 2 |

Only the last column uses the mixed English and early vocabulary, which includes fragments and abbreviations. In the two observed six-link hits, one favored pair of splits reads OS SO SC OS and OUT WE RS. Accepting more spellings and token types can produce technically valid strings without making the message more credible.

The [C++ enumeration](../src/attestation/outside.hpp) visits 1,229,228 extensions across the eight rows. The [independent check](../src/runs/outside.py) compares each total with the branch count and verifies every retained witness. [Results](results/runs/attestation/outside.tsv) give best readings and all counts by lexicon and short-word limit. An edit count of 2 in that file means no interpretation within one change.

With [the vocabulary inputs](attestation.md) prepared, run

```sh
OMP_NUM_THREADS=4 build/attestation_outside data build/inputs build/outputs/spacing/terms.tsv build/attestation
python3 -B src/runs/outside.py data build/attestation
```

The [link sensitivity experiment](unlink.md) tests how much of this depends on the proposed run.
