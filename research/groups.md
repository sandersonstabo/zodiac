# Changing the letters of an old key

The [two solved keys](overlap.md) occasionally keep pairs of signs together while changing what they stand for. Could one of the two old keys work on both short ciphers if we replaced every letter in it with another letter? In the [planned tests](groups-plan.md), the answer was weak. Even allowing a separate choice for each sign missing from an old key, the best readings contained isolated English fragments surrounded by nonsense. Shuffled groups often did better.

## Blind trials

The [77 planted pairs](coupling.md) reproduce the two length and sign-count profiles. Their two excerpts do not overlap within a pair. Different pairs can overlap and the two rows for each run use the same texts. Each trial discloses which signs stand for the same letter except for signs masked as absent from that old key. Group names are assigned in order of appearance and reveal no literal letter. This gives the search much more information than is actually known for Z13 and Z32. Both real groupings have 15 distinct known groups. Planted examples have 12–19.

| Language sample | Missing signs as in | Mean correct of 45 | Median | At least 40 | All 45 | Entire short / long | Truth scores higher than search | A single move beats truth |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| [Brown](results/groups-brown.tsv) | Z340 | 27.4 | 34 | 28 | 5 | 26 / 5 | 3 | 65 |
| Brown | Z408 | 17.8 | 10 | 13 | 1 | 14 / 1 | 5 | 68 |
| [Books](results/groups-books.tsv) | Z340 | 29.6 | 37 | 32 | 5 | 25 / 7 | 12 | 67 |
| Books | Z408 | 22.9 | 23 | 14 | 1 | 16 / 1 | 8 | 69 |
| [Books, deeper search](results/groups-books-deep.tsv) | Z340 | 34.7 | 41 | 44 | 5 | 35 / 7 | 1 | 67 |
| Books, deeper search | Z408 | 27.4 | 36 | 29 | 4 | 23 / 5 | 1 | 69 |

Every row has 77 trials. The answer consists of the literal deciphered letters, including unusual spelling. A higher score for the true solution means the optimizer definitely missed a better candidate. A single move beating the truth shows a different failure. Even an exact optimizer for this score would prefer an incorrect answer. Both failures can occur in one trial. For the book model the counts of better one-move alternatives have medians of three and four. This limits what can be achieved by spending more time on the same score. Neither the planted ciphertexts nor their answers enter the language model.

## Printed-order test on Z13 and Z32

Each entry is the number of equally good or better shuffled arrangements out of 999. No arrangement passed a one-in-twenty threshold. Each model uses a new search with the same budget and seeds. Counting the observed case with the shuffles gives the smallest inclusive rank of 176 in 1,000.

| Earlier grouping | Language sample | Shuffle covered signs | Also hold multiplicity in both texts fixed |
|---|---|---:|---:|
| Z340 | Brown | 175 | 266 |
| Z408 | Brown | 878 | 852 |
| Z340 | Books | 202 | 248 |
| Z408 | Books | 780 | 706 |

The [scores and best strings](results/groups-ranks.tsv) are optimization outputs with no independent support. The two samples share the same 1969 letters and a quarter of the model weight. They are sensitivity checks on the same data. Each used 512 starts of 24,000 attempts, plus local improvement. The deeper blind trials used 4,096 starts of 36,000 attempts. We also tried shorter preliminary runs. Search quality varies by assignment and random seed.

## Reproduction

- Use the [validation inputs](validation.md). For the optional book sample take the first training shard, [train-00000](https://huggingface.co/datasets/emozilla/pg19/tree/d2f3c93e25bc848bd62bec2aa27a6bec14f4faf4/data), SHA-256 `589252c8a3e870278db2b5d3f0da73e4845085e852cb024056c37b76d088ba41`. For each text in file order keep ASCII letters only, uppercase them and add LF. The 1,244 lines of `build/inputs/general.txt` give 370,290,257 bytes and SHA-256 `a8fd3a20a09f1c20932e2aaa97ff778a805125dfe93218e08b1fc6823d7ecd6b`.
- Run `build/groups build/inputs 0 512 24000` for the planted trials. Set the first number to 999 for the shuffles. Append `--books` for the large sample. The deeper trial uses `0 4096 36000 --books`. The output scores use the [earlier log scale](reuse.md). The shuffle summary counts control scores at least as large as the corresponding observed score. The original Brown shuffles predate the four diagnostic columns. Only the training trials use those columns.
- The [search](../src/groups.hpp) scores both texts with up to four letters of context, restarting at the boundary. A move exchanges the letters of two known groups, exchanges one with an unused letter, or changes a free sign. Simulated annealing cools exponentially from 4.5 to 0.12, followed by steepest ascent until no single move improves the score. Eight OpenMP workers ran the main comparison. The native build uses AVX-512 to update 48 lanes in three blocks, leaving three lanes at zero. The [tests](../tests/groups.cpp) compare the vector updates with scalar updates and full rescoring and check every type of move against a fresh key. A second build with `-DNATIVE=OFF` reproduced the 154 trial scores and letter counts at 16 starts of 4,800 attempts.
