# What do the locations of the repeats add?

**Very little of the apparent advantage of simple substitution depends on where the signs repeat.** Across the six language settings, Z13's full equality pattern is 107 to 2,984 times as likely under the one-sign rule as under the full historical inventories. If both processes must produce one triple, three pairs and four singles, the same comparison is only **1.38 to 2.30**. If we also know there is a word boundary after IS, the observed arrangement itself receives close to the probability of a uniform arrangement in the one-sign model.

## Controls with the plaintext hidden

The [design](shape-plan.md) uses the literal readings without normalizing spelling. Take every consecutive 13-letter fragment in recovered reading order from the first 390 cells of Z408 and the 340 cells of Z340. For each fragment use the historical ciphertext or replace every distinct plaintext letter with its own distinct sign. Score the resulting equality constraints alone. The Brown and books models both assign a probability to every letter sequence. They have a common 25% component trained on seven early letters.

The table counts cases where one sign per letter has higher probability than the full set of homophones. The full inventory and its reading-order noise parameter always come from the **other** cipher in this table. The last two columns describe a deliberately simplified version of the same text.

| Language | Historical Z408 / 378 | Historical Z340 / 328 | Simplified Z408 / 378 | Simplified Z340 / 328 |
|---|---:|---:|---:|---:|
| Brown, span 3 | 2 | 89 | 330 | 311 |
| Books, span 3 | 2 | 87 | 330 | 309 |
| Brown, span 5 | 2 | 92 | 330 | 313 |
| Books, span 5 | 2 | 92 | 330 | 312 |

Only two historical Z408 windows and six historical Z340 windows actually have one sign per letter. In the rest a literal letter uses more than one sign, so the model would rule out the true reading even if it preferred simple substitution after the letters were hidden. The score frequently gets the process wrong on Z340. No historical window reaches the Z13 likelihood ratio in the corresponding comparison. Of the 706 simplified windows, 35 to 43 reach that ratio. Overlapping fragments, fixed historical writings and shared training material limit any interpretation of these counts as rates for future messages.

[Window results](results/emission/windows.tsv) include both inventory choices and an estimate for Z13 checked against exact summation. Each distinct pattern uses 16 independent batches of 8,192 particles per model. An uncertain comparison in the table file has an absolute log ratio less than twice its estimated numerical standard error. Identical equality patterns reuse the same estimate. No hidden letters enter the likelihood calculation.

## Conditioning out the counts

A transposition preserves the multiplicities. In a particular model let P be the exact summed mass of Z13's equality pattern, D the probability of eight different signs in thirteen positions, and H the probability of the observed unordered multiplicities. Since the pattern implies both count events, the corresponding conditional probabilities are P/D and P/H. Divide each probability for one sign per letter by the corresponding full-inventory probability. The intervals below are ranges over the five sign settings. The last column compares P/H under one sign per letter to a uniform arrangement, using [the proved count of 900,900 arrangements](../src/Zodiac/Profiles/Statements.lean). It does not involve the historical inventories.

| Training | Start | P ratio | P/D ratio | P/H ratio | One-sign P/H × 900,900 |
|---|---|---:|---:|---:|---:|
| Brown, span 3 | Reset | 142–2,768 | 1.71–2.44 | 1.83–2.23 | 1.299 |
| Books, span 3 | Reset | 135–2,592 | 1.66–2.44 | 1.78–2.15 | 1.185 |
| Brown, span 5 | Reset | 145–2,984 | 1.62–2.50 | 1.75–2.30 | 1.279 |
| Books, span 5 | Reset | 139–2,720 | 1.65–2.44 | 1.76–2.15 | 1.216 |
| Brown, span 5 | [After IS](boundary.md) | 131–2,982 | 1.60–2.61 | 1.68–2.30 | 1.045 |
| Books, span 5 | After IS | 107–2,188 | 1.34–2.12 | 1.38–1.81 | 0.945 |

The full inventories put H between 0.00545% and 0.1045%. Using one sign per letter puts H between 7.73% and 7.94%. The maximum estimated standard error of the endpoint P/H ratio is 0.019. These are numerical errors only. A uniform arrangement is a convenient reference conditional on counts. It could arise if a message were uniformly permuted. A particular route proposed on independent grounds has to be evaluated separately.

## How the calculation works

The [sampler](../src/emission/frequency.cpp) generates 64 blocks of 400,000 plaintexts per language setting, 153.6 million in total. For each plaintext, group repeated letters by how many times each occurs and how many signs it has. A singleton always produces one singleton sign. For each repeated letter, the [occupancy calculation](../src/emission/occupancy.hpp) starts at slot zero by rotation symmetry. It enumerates transitions on one circle, keeping the current slot and use counts. Renaming the circle has no effect on multiplicities. A one-sign draw gives the same slot every time. Mix that outcome with the full-wheel distribution independently by letter.

Two small convolutions suffice. One tracks the number of occupied slots through eight. The other tracks pairs through three and triples through one, discarding any history with a fourth use of a slot. At thirteen positions the desired counts of pairs and triples leave exactly four singletons. This works because a particular slot cannot belong to two letters. Integrating a uniform restriction probability q uses the same seven weights as the [short likelihood](averaging-plan.md).

The check generates actual signs for the full wheel, one-sign rule and uniform mixture. The largest standardized difference in absolute value between direct frequencies and summed conditional estimates was 2.82 across both events and all settings. Both use the same plaintexts, so the uncertainty comes from paired block differences. [Small enumerations](../tests/emission/occupancy.cpp) additionally compare the recurrence with explicit paths, including all possible starts. See the [conditional estimates](results/emission/conditional.tsv) for all seven knots and the mixture.

## Reproduction

Use the local project build and inputs. For each row below run the two commands with the indicated values. The blind controls use the four reset rows only. The analysis also needs the [short likelihood tables](sparse-plan.md).

```sh
folder=research/results/emission
build/emission_blind "$corpus" "$span" 8192 16 "$blind" > "$folder/blind-$corpus$span.tsv"
build/emission_frequency "$corpus" "$span" "$context" 400000 64 "$sample" > "$folder/frequency-$corpus$span-$context.tsv"
python3 -B src/emission/shape.py "$folder"
```

| corpus | span | context | blind | sample |
|---|---:|---|---:|---:|
| brown | 3 | reset | 91452231 | 43468227 |
| books | 3 | reset | 1252218 | 614929 |
| brown | 5 | reset | 823417 | 9727884 |
| books | 5 | reset | 6320458 | 4831484 |
| brown | 5 | after | | 6527194 |
| books | 5 | after | | 9238746 |
