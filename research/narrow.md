# The placement with only 6,069 short readings

A highly restrictive placement can still admit many completions. Under printed shared sign cycles, INCHES at 7 and RADIANS at 26 ranks **119th of 119** by number of Z13 readings, yet [21st of 119 by complete pairs](mass.md). It touches all five shared signs. The [comparison plan](narrow-plan.md) specifies a test of whether those signs now look like useful language.

## What the placement fixes

Use `b` for the letter on the circled sign, `n` for the letter on sign N, and `k` for the letter on sign K. Each variable denotes one capital. The whole short text has to read

```text
C A n I b k b H b N n C H
```

Let S be the 17 letters absent from the two unit words, `BFGJKLMOPQTUVWXYZ`.

1. Choose b from S.
2. Choose n from S or H, excluding b.
3. Choose k from S or C, D, E, I, N, excluding b. It may equal n.

These choices are both necessary and sufficient. [Domain](../src/Zodiac/Narrow/Domain.lean) proves equivalence to a full shared key with cycles, and [Count](../src/Zodiac/Narrow/Count.lean) proves that the 17 × 17 × 21 = 6,069 strings are distinct. The proof does not assign any particular reading to the writer.

## Language test

Keep the 6,069 strings as a set. Relabel the five fixed values `CAIHN` everywhere in the set in all 120 possible orders, including their appearances in variable positions. The comparison sets are artificial controls. They need not fit the original unit words. Score all 728,280 strings using the [causal letter models](exhaustive.md). The four-letter context MEIS comes from MY NAME IS. The primary comparison is the first row.

| Model | Context | Rank of total weight | Rank of best single string | Share of weight in top string |
| --- | --- | ---: | ---: | ---: |
| General | None | 23 | 20 | 86.6% |
| General | MEIS | 32 | 31 | 56.5% |
| Writer mixture | None | 27 | 24 | 84.0% |
| Writer mixture | MEIS | 40 | 36 | 77.7% |

Ranks count all orders equaling or exceeding the observed score. Total weight is the sum of exp(−cost / 4096) over a family, using rounded log costs. The same candidate `CATIONOHONTCH` won within the actual family in all four settings. It is an example of a strong preference among poor options. In the first comparison, the leading control family has 758 times the total weight of the real order. [All scores](results/narrow/scores.tsv) include the leading string for each family.

None of the 120 families had an exact match or a one-substitution match in the [checked windows](results/narrow/matches.tsv). This includes 706 solved-cipher windows, 11,461 windows of letters, 4,739,928 Brown windows and 370,274,085 book windows. The book sample is one shard. The comparison does not include insertions, deletions, phonetic neighbors or rearrangements of printed signs. The absence of hits even among the controls limits what one can infer from zero.

## Verification

The [enumerator](../src/mass/language.hpp) tries all 26³ assignments to the three remaining signs and requires at least one complete shared key. It checks for duplicate readings across families. The [test](../tests/mass/language.cpp) compares the occurrence index against direct Hamming distance, including mutations at every position. An independent calculation of the five-gram costs reproduced all 480 winners, numbers of ties and total weights to relative tolerance 10⁻¹⁴. A separate scan of Brown and the books retained 1,459 windows after imposing necessary repetition and fixed-letter constraints, then checked them against the permitted choices above. None fit within one change.

Use the [training inputs and corrected cost files](exhaustive.md) and a release build.

```sh
mkdir -p build/outputs/narrow
build/narrow build/inputs build/outputs/exhaustive build/outputs/narrow
```
