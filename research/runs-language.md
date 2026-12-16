# How close are the overlap patterns to real spelling?

**There were no hits in the prepared Zodiac material.** Even with two spelling changes, none of the 60,835 intervals in the letters and explained portions of the two solved texts fits a four-letter strict overlap or a five-letter overlap with one broken turn. The longer book collection does have accidental matches under free letter counts. Applying *either* solved inventory separately removes every one.

This implements the [spelling plan](runs-language-plan.md) after the [overlap calculation](runs.md). It tests the spelling of X alone. The two messages would not need to quote the same source, and the historical message could be outside these texts. The experiment measures whether the resulting repetition patterns are easy to reproduce in prose.

## Results with free sign counts

A hit is a source interval within the stated number of edits of at least one eligible X. The table counts each interval at the smallest cost within its column group. Different starting positions and lengths can overlap. Adjacent exchanges, insertions, deletions and substitutions each cost one. Spelling is literal. The last 18 symbols of Z408 are excluded.

| Material | 13-letter windows | Three, exact | Three, one edit | Four, one edit | Four, two edits | Five, two edits |
|---|---:|---:|---:|---:|---:|---:|
| Earlier seven letters | 7,278 | 0 | 0 | 0 | 0 | 0 |
| Seven later letters | 4,183 | 0 | 0 | 0 | 0 | 0 |
| Z408, 390 letters | 378 | 0 | 0 | 0 | 0 | 0 |
| Z340, 340 letters | 328 | 0 | 0 | 0 | 0 | 0 |
| 24 other comparison works | 1,121,944 | 0 | 4 | 0 | 3 | 5 |
| Brown | 4,739,928 | 0 | 15 | 0 | 21 | 17 |
| Books | 370,274,085 | 5 | 1,155 | 6 | 1,212 | 1,260 |

No exact fours, exact fives or one-edit fives appeared anywhere. The search for three letters used lengths 12–14, the others 11–15. Each length contributes roughly as many opportunities as the 13-letter count. There were 1,851,370,425 book intervals and 23,699,640 Brown intervals for the wider search. Requiring whole words in the [40 prepared texts](passages.md) removes all hits, with 303,653 eligible intervals at lengths 11–15. Brown and the books were scanned without word boundaries.

The first four-letter near match in one book cell is `HESTATETHEHE`, which can become `HHESTATETHEHE` with an extra H. It need not start on a word boundary. A typical source of multiple hits is a single passage containing SHE FEELS SHE in *H.M.S. Pinafore*. Three cuts at lengths 12–14 meet the two-edit condition there. Brown contains a separate example of that phrase. This illustrates why interval totals cannot be treated as independent observations. Even in the book collection the two-edit rates are below one per million intervals. A zero in the shorter material is therefore unsurprising. This is weak support for expecting any of the strict shapes to resemble a passage, and an inadequate basis for rejecting an invented name or unusual spelling.

[Detailed results](results/runs/spelling.tsv) give counts at each length, denominators, source identifiers and one example at the first matching interval of each positive cell. Positions start at one in the normalized text. A reading in the final column is just one valid witness. The comparison with solved inventories uses every letter capacity separately, including zero counts.

## Search and checks

The [scanner](../src/runs/spelling.hpp) starts with each permitted shape and generates all strings reachable within the edit budget, treating letters as variables. One edit introduces at most one new letter. The alphabet of variable names can therefore grow by one at each step. Each resulting string is indexed by length and the distance to the previous occurrence of each letter, with zero for a first occurrence. This identifies equality patterns exactly. A preliminary bit filter can only admit extra lookups. The full index checks every hit.

The scan maintains those distances in a sliding window. Only the next occurrence of the outgoing letter can lose a prior occurrence. For a lookup, letters still present in the edited pattern fix their values from the interval. For a variable removed by edits, choose any unused letter of the prescribed capacity. Choices for different sizes cannot compete. Processing records in order of distance keeps the smallest cost for each model. Changes may touch the same position twice. The [independent tests](../tests/runs/spelling.cpp) compare against direct edits on every string of lengths 3 through 7 over a four-letter alphabet, check all sliding signatures against fresh calculations and plant two-edit variants of a thirteen-letter pattern.

With the prepared inputs and the [class table](results/runs/classes.tsv), run the following from the project root.

```sh
cmake --build build --target run_spelling test_spelling
ctest --test-dir build -R runs_spelling --output-on-failure
OMP_NUM_THREADS=4 build/run_spelling research/results/runs/classes.tsv data/solutions build/inputs all > research/results/runs/spelling.tsv
```
