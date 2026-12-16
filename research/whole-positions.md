# Testing the two-sign contradiction against other layouts

The [joint M and O contradiction](complete-texts.md) is a compact way to rule out 118 full-message spellings. It depends on where five shared signs sit. Across all comparison layouts, 18.06% are ruled out by that pair of tests and 70.84% are ruled out by full rotations.

## What stays fixed

Keep the printed Z13 and the three repeated pairs in Z32. Place A, E, M, the hook `[` and `z` in any five different singleton slots of Z32. Once assigned, the other singleton signs are interchangeable. The [plan](whole-positions-plan.md) gives four comparisons. The counts below are numbers of layouts for which **none** of the 118 spellings work.

| Layouts | Total | M and O alone | Full common rotations | Full rotations and eight X letters |
| --- | ---: | ---: | ---: | ---: |
| All five placements | 7,893,600 | 1,425,908 | 5,591,446 | 6,378,024 |
| Permute the five original slots | 120 | 12 | 74 | 84 |
| Move A, E and M among singleton capitals | 2,730 | 494 | 1,857 | 2,076 |
| Also keep M just after A and z two after E | 7 | 1 | 4 | 5 |
| Printed | 1 | 1 | 1 | 1 |

The groups overlap. The original is the sole layout of the seven where just these two tests eliminate every spelling. Those two spacings and those two signs were noticed in the real example. The fraction 1/7 is descriptive.

## Why projecting away private signs works

A cyclic list of distinct signs remains cyclic on any retained subset after deleting the others. A fragment remains a fragment, including when it becomes empty. For the converse, the implementation checks there are enough unused letters to assign each private sign a different one. A one-sign cycle handles any repetitions. The same argument works when X must have eight different letters, provided the shared signs have different values.

Each spelling determines the letter at all Y sites and the cyclic order of its signs from their order of first occurrence, whenever Y fits at all. These are stored as bit sets. X restricted to common signs reads `AEzM[AM`. For each position, find the next occurrence of its letter in this projection. Its sign must be the successor in the order read off Y. A spelling passes exactly when all such edges agree. For the weaker two-sign test we check only whether each of O and M contains every other sign for its letter in its own repeated interval.

[Distributions](results/runs/connected/positions.tsv) count layouts by the number of surviving spellings. [Individual rows](results/runs/connected/carriers.tsv) count how many layouts allow a given spelling. The [test](../tests/attestation/positions.cpp) compares against direct constraint graphs. The [corresponding sign repair experiment](copied-sign.md) keeps these placements.

```sh
cmake --build build --target attestation_positions test_attested_positions
ctest --test-dir build -R '^attestation_positions$' --output-on-failure
build/attestation_positions research/results/runs/whole/edits.tsv research/results/runs/connected
```
