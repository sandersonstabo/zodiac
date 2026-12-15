# What four placements can tell us about Z13

**Exactly 21,589,303,680 distinct uppercase Z13 readings can accommodate four particular ways of placing RADIANS and INCHES, taking the union.** Every such reading accepts at least one of the four. A smaller selection from all 420 placements misses some of these readings. There are exactly twelve ways to choose a minimum set. A single placement occurs in all twelve.

This is a consequence of the two printed sign sequences and the model below. It gives a fast test for eliminating readings and a warning about false positives. It gives no reason to believe that any individual placement was intended.

## Assumptions

Each sign decodes consistently. All signs decoding to a given letter occur in a fixed cyclic order. Either message can start anywhere on that cycle. The order and the assignments must work in both messages. Both words are correctly spelled, with no overlap, in either order. Other Z32 positions can contain any capital consistent with the key. There is no linguistic score or assumption about the sender's identity. Relaxing exact rotation can change all these conclusions. The [solved examples](lapses.md) include lapses.

Call a Z13 reading eligible here when two tests pass.

1. At least one full key satisfies the cycle rule for both ciphers, before placing the two words.
2. None of the four repeated Z13 signs `A N 0 M` decodes to a letter of RADINSCHE. These are the nine distinct letters in the two words. The digit 0 denotes the triply repeated circled sign in the [transcription](../data/sources.md).

Positions start at one. Each row gives alternatives for one of the four choices. Each alternative has the same extra condition for an eligible key. The letters in the last column are forbidden as values of any of the three Z13 signs `E z K`. The single hook `[` has no such restriction.

| First word | Its start | Second word | Possible starts | Extra forbidden values |
|---|---:|---|---|---|
| INCHES | 12 | RADIANS | 18 or 19 | C |
| RADIANS | 14 | INCHES | 21 | R or S |
| RADIANS | 12 | INCHES | 19 or 20 | D |
| INCHES | 11 | RADIANS | 17, 18 or 19 | H |

Take one choice per row. The first start offered in each row makes the two words adjacent. Of the four disjoint sets C, RS, D and H, three assigned letters cannot meet every one. At least one row therefore works. An eligible key need not pass the second row. A reading with `E` assigned R, for instance, cannot use it.

## Why the test is exact

A second occurrence of the same sign completes one or more turns of its cycle. Between two consecutive appearances every companion sign for that letter has to occur. No sign private to Z32 can appear between two printed Z13 signs. Thus if every unit letter occurs on a sign private to Z32, none can also occur on a repeated Z13 sign. All the displayed placements meet this condition.

There is another restriction in Z32. A value placed on a repeated sign such as O has to respect the signs between its two appearances. For instance, RADIANS at 12 places D on O at 14. The signs E, z and K do not occur between the two Os at 6 and 14. The hook occurs at 8. This explains the D condition. Lean checks the necessary conflicts in the four adjacent placements. For sufficiency it enumerates possible groups among the four single Z13 signs, constructs a cycle for each relevant group and extends the partial assignments to the rest of Z32. It uses the same construction for the four alternatives with gaps.

The [equivalence](../src/Zodiac/Interior/Cover.lean) also applies to the union of **all** placements in which every distinct unit letter occurs on a Z32-only sign. Other placements can assign some unit letters entirely through shared signs. This explains why the broader [C++ count](units.md) is larger, at 23,023,311,208. The proved subset accounts for 93.77% of that total.

## Proving minimality

Set the values of `A N 0 M` to B, F, G, J respectively. These are artificial keys picked to separate possibilities. The following list gives every placement that can extend each witness, out of 420. An ordered pair gives the position of the first word and the position of the second.

| Values of E, z, K, hook | First word | Possible pairs of starts |
|---|---|---|
| D S H S | INCHES | (12,18), (12,19) |
| D C H C | RADIANS | (1,13), (14,21) |
| C S H S | RADIANS | (12,19), (12,20) |
| R D C C | INCHES | (11,17), (11,18), (11,19), (11,20) |

These four sets are disjoint. A set covering every eligible reading has to hit each of them, so four placements are necessary. A proof using only pairwise sign conflicts would miss a constraint. If the hook has the same value as E, z or K, [its predecessor in the cycle](../src/Zodiac/Interior/Predecessor.lean) rules out occurrences of that letter in the first seven signs of Z32. The [ten existence proofs](../src/Zodiac/Interior/Checks.lean) check all the surviving choices.

For a set of size four there are now 2 × 2 × 2 × 4 = 32 possibilities up to order. With the same four repeated values, assigning D C H D and D S C D to the single signs eliminates 20 possibilities. These two witnesses are sufficient to require the second row's (14,21) and to eliminate the fourth row's (11,20). [Classification](../src/Zodiac/Interior/Classification.lean) proves the two directions of the resulting characterization, the twelve-element count, distinctness up to permutation and the common placement.

## Counting texts once

The [statement](../src/Zodiac/Interior/Scope.lean) counts strings, so multiple full keys, cycles or placements producing one string cannot increase the count. [Census](../src/Zodiac/Interior/Census.lean) proves it by transporting a finite count for the 26-letter alphabet to uppercase character strings. The [capacity calculation](../src/Zodiac/Capacities/Numbers.lean) first partitions the eight old signs by equal values. It excludes the nine unit letters from any group containing a repeated sign. Assignment without replacement to the groups counts the distinct readings. The C++ [orientation table](results/reversal/repeated.tsv) independently gives the same number when the active column is a dash.

The closest work checked for this comparison includes a [separate study of key reuse and cycling](https://github.com/winchxyz/zodiac-z13-z32/blob/main/REPORT.md) and the [Cipher Explorer analyses](https://thezodiacarchive.com/findings). I did not find the minimum-cover calculation there. This is a local research result without a priority claim. [Recheck the Lean proofs](proofs.md#rechecking-the-work).
