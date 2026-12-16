# One three-letter alignment survives both solved inventories

Suppose the short reading must work with the **numbers of signs per letter** in both known keys. With a common strict cycle per letter and a plaintext run of three or more letters, **X11–13 and Y8–10 are the only possible match of that length**. Every such X puts L at positions 3, 6, 10 and 11. The counts are deliberately restrictive assumptions. No evidence requires the writer to keep the same counts across messages.

The [proof of the restriction](../src/Zodiac/Runs/Last.lean) needs just a shared cyclic key with these readings plus the two size tests on X alone. The [count proof](../src/Zodiac/Runs/Counts.lean) then imposes actual capacities on *both* messages. It allows different rotations and starting positions in the two tests. It works from the [Z408](../data/solutions/z408-key.tsv) and [Z340](../data/solutions/z340-key.tsv) tables, with absent letters given zero signs. All coordinates below start at one. X is Z13 and Y is Z32 in the [working transcription](../data/sources.md).

## Why L is forced

If a letter uses a sign twice, the distance between successive uses of that sign in its own projected sequence fixes the size of its cycle. Extra signs cannot be inserted in a completed turn. This gives a very short table of possibilities when the reading of X must work under both profiles.

| Signs per letter | Letters with that count in both |
|---:|---|
| 1 | C G M V |
| 2 | None |
| 3 | L |
| 4 | O S |
| Higher | None |

Use the [four possible three-letter starts](runs.md). If N and M have the same value then neither the hook nor A can have it. The circled sign is isolated. The last six signs then include a projected M N M, which would force a two-sign cycle. This excludes (1,8) and (2,9). The remaining two starts both require N and the hook to agree.

The [earlier exclusions](rotations.md) prevent the crosshair and M from joining N and the hook. There can be no two-sign cycle. Only K can fill out the cycle, which therefore has order N, K, hook and returns to N. Its size three forces L. Now A cannot share its value with M since that would require a two-sign cycle M A M. Only E and the crosshair can still accompany A. One of them would require a two-sign cycle. Both would require a second letter with three signs. This excludes (2,7), which needs A and the crosshair to agree. Only (11,8) remains, where X ends in `NAM` and Y has `[AM`. A four-letter match would contain two three-letter starts.

## Count the readings

The [formal definitions](../src/Zodiac/Runs/Support.lean) distinguish a fixed X reading from a fixed reading of both messages. In either case, write the thirteen letters as follows, with L literal.

```text
a e L z d L d m d L L a m
```

* Choose a, d and m as three distinct letters from C G M V, in 24 ways.
* The two free values e and z must occur in both solved tables and avoid a, d, m and L. That leaves 17 values for each. Unequal values give 17 × 16 choices.
* Equal values require at least two signs in both tables. The eligible letters are A D E I N O R S T, giving nine choices.

All 24 × (272 + 9) = **6,744** short readings extend under both inventories if the long key can change between the tests. For **6,600** of those readings the whole mapping can stay fixed. These are counts of distinct X strings. Different placements, phases or unused signs do not count again.

To see the loss, consider the repeating Y signs C and O. They need different letters, each completing a cycle of the same size under both tests. Neither can use any value in X. L is already used. The letters with equal positive sizes still available are O, S and whichever member of C G M V was left over. If e and z consume two different members of this set, only one is left. This excludes 24 × 3 × 2 = **144** readings. The [necessity proof](../src/Zodiac/Runs/Reserve.lean) handles the change of cycle orders too.

For sufficiency, the [constructions](../src/Zodiac/Runs/Layouts.lean) group C, 9, J and the vertical stroke on a size-four cycle in that order. The O sign either cycles alone or uses k, f and 8 in that order. The other private signs can be assigned in reading order to available letters. [Lean verifies](../src/Zodiac/Runs/Palette.lean) the use of unused slots and [selects suitable letters](../src/Zodiac/Runs/Spare.lean). The [144 exceptions](../src/Zodiac/Runs/Exceptions.lean) have two separate constructions. A second calculation starts from all feasible patterns in each profile, intersects them by actual letter choices and constructs full strings. The [complete witness table](results/runs/robust.tsv) contains one row per surviving X and a dash for a missing common reading.

The result is a stringent way to check a proposed method. Taking the intersection removes useful language too. The [literal passage test](runs-language.md) found no exact example of even the wider single-profile three-letter class in the comparison texts.

## Reproduction

From the local project, after setting up the [Lean environment](proofs.md), run the following.

```sh
lake build Zodiac.Runs.Counts
python3 -B src/runs/catalog.py data/raw research/results/runs
python3 -B src/runs/profiles.py data research/results/runs
python3 -B src/runs/robust.py data research/results/runs
PYTHONPATH=src/runs python3 -B -m unittest discover -s tests/runs
```
