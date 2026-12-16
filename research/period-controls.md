# How often would the historical periods reject the known answer?

**All 37 matching windows in the two solved messages fail the rule that produced the single connected phrase.** This changes how much weight to give the [placement proof](placement-links.md). A unique answer under a condition that excludes known answers is weak evidence.

Use the [literal key output](../data/sources.md) for the first 390 signs of Z408 and all of Z340 in recovered reading order. Take every window of 32 consecutive signs. Match the Z32 histogram by requiring 29 distinct signs and no sign occurring more than twice. This means exactly three doubletons and 26 singletons. Their positions and identities can differ from those in Z32. A separate comparison uses the printed order of Z340 and moves the plaintext along with its signs. This compares ordering effects on the same message. See the [plan](period-controls-plan.md).

## The reason for rejection

If a letter uses a fixed cycle of distinct signs and one sign appears twice, the whole cycle must appear in the projection onto that letter. Its size is then the number of distinct signs in the projection. No two different sizes can work. For each matching window at least one of the repeated signs represents a letter with incompatible historical periods even when one sign is added to every missing letter. This single check already excludes the known answer. For example, the first 32 signs of Z340 in recovered reading order provide a matching window. The signs `+`, `V` and `F` each repeat. Their literal letters are H, O and F. The respective Z408 periods are 2, 4 and 2. The Z340 periods are 1, 4 and 1. H and F both fail the equality check.

| Source and order | Matching windows | Maximum disjoint | One conflicting letter | Two | Three |
|---|---:|---:|---:|---:|---:|
| Z408 | 29 | 5 | 13 | 15 | 1 |
| Z340 reading | 8 | 2 | 0 | 2 | 6 |
| Z340 printed | 23 | 5 | 4 | 9 | 10 |

Count a conflicting letter once even if it has several repeated signs. Here a conflict means just that the letter is outside the generous common-period list C G J K L M O Q S V X Z. Full rotation failure can also have other causes. [Lean](../src/Zodiac/Controls/Rejection.lean) rules out **any** assignment with the exact known plaintext for every matching window, under both missing-letter conventions. The [data check](../src/Zodiac/Controls/Coverage.lean) verifies the published reading order against the local transcriptions and the counts of matching windows.

## Other assumptions

Each entry gives the number of **known plaintexts accepted**. A free period permits any positive number of signs per letter, still in strict cyclic order. The original profile requires the period counts from the source itself. The capacity test only bounds the number of different observed signs per letter by both inventories, ignoring order. The last three columns impose both full sets of periods with allowances for zero, one or two failing letters. Every occurrence of a failing letter is exempt. This allowance is different from changing up to two characters. Missing letters get zero signs in this table.

| Source | Windows | Free period | Original profile | Both capacities | Both strict | ≤1 failure | ≤2 failures |
|---|---:|---:|---:|---:|---:|---:|---:|
| Z408 | 359 | 204 | 156 | 117 | 8 | 28 | 107 |
| Z340 reading | 309 | 6 | 2 | 122 | 0 | 0 | 1 |
| Z340 printed | 309 | 69 | 44 | 89 | 2 | 12 | 52 |
| Z408 matched | 29 | 22 | 20 | 10 | 0 | 4 | 14 |
| Z340 reading matched | 8 | 1 | 0 | 0 | 0 | 0 | 0 |
| Z340 printed matched | 23 | 12 | 4 | 2 | 0 | 2 | 7 |

Assigning one sign to absent letters raises strict acceptance for Z408 to 11 of 359. It leaves all matched strict counts at zero. The passing rates differ greatly between the two ciphers. The windows overlap and the profiles were learned from the very same two ciphers. These are diagnostic checks, with no calibrated probability for a new cipher.

## Implications for Z32

Run the original [grammar](grammar-plan.md) with AND or PLUS and no X. Each placement counts the order, the two phrases, the joining word and start. The third column of results below takes the intersection of the two lists of placements, even if they complete the unspecified letters differently. The last column requires one complete Y that works under both.

| Treatment of missing letters | Z408 | Z340 | In both lists | Shared complete text possible |
|---|---:|---:|---:|---:|
| Excluded | 784 | 338 | 199 | 1 |
| One sign | 857 | 523 | 338 | 1 |

With the observed profiles, the 199 shared placements cover 130 distinct strings including order and join after dropping the start position. They split into 81 with AND and 118 with PLUS. The remaining single placement admits 628,678,699,950 different complete strings. The table distinguishes a shared *placement* from a shared *completion*.

## Reproduction

```sh
python3 -B src/runs/periods.py data research/results/runs/periods
PYTHONPATH=src/runs python3 -B -m unittest discover -s tests/runs -p test_periods.py
```

The [window table](results/runs/periods/windows.tsv) lists failing letters for each criterion. A dash means none. The [coverage table](results/runs/periods/coverage.tsv) includes both missing-letter conventions. The [connected placements](results/runs/periods/connected.tsv) include completion counts and one checked witness each. The count tests in the program were cross-checked with the independent successor and predecessor test from [wheels.py](../src/runs/wheels.py). The Lean result covers the exact rejection theorem. The additional program counts have separate computational checks.
