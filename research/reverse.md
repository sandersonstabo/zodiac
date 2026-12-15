# The direction of inference matters

Under a fixed rotation with fresh starting points, **Z13 excludes 86.9624% of otherwise legal Z32 readings.** In the other direction, [Z32 excludes just 0.3264% of Z13 readings](inventory.md). Both figures count distinct strings over 26 letters, giving equal weight to strings regardless of language. They measure the strength of an extra condition within a model.

With ordinary shared substitution alone, either side always extends. Fix one reading of Z32 and its 29 sign values. The three missing Z13 signs can be chosen in 26³ = 17,576 ways. Fix Z13 instead and the 24 remaining signs allow 26²⁴ completions. Cycling changes this substantially.

| Strict rotation in printed order | Count of different 32-letter strings |
| --- | ---: |
| Z32 by itself | 38,715,344,766,210,937,500,000,000,000,000,000,000,000 |
| Also compatible with the shared signs in Z13 | 5,047,556,744,213,511,019,706,133,423,262,826,496,000 |
| Also admits a complete Z13 | 5,047,554,620,787,178,237,457,076,720,962,666,496,000 |

The main loss comes from the shared signs. For example, the letters at positions 9 and 10 of Z32, the adjacent A and M, cannot occur anywhere else in Z32 outside positions 8, 9, 10, 27 and 29. Each of A and M repeats in Z13. A fixed cycle that returns to one of them must have used all its signs there. None of the 24 signs unique to Z32 could therefore carry that letter.

## A way to score a Z32 proposal by hand

1. Check the three repeated signs in Z32. For each plaintext letter take the sequence of signs representing it, in order. It must be part of a repeating cycle with one copy of each sign. Remove the three unshared signs from Z13, leaving `AEzM[AM`. Each letter's signs in this sequence must fit the same cycle as in Z32, with a fresh starting point. A failed check means no extension under these assumptions.
2. Let **r** be the number of unused letters. The circled sign in Z13 can only use one of these. It has two return gaps containing different signs, K and M. No other sign can belong to its rotation. With no unused letters there are no completions.
3. Let **h** count how many of M, the crosshair and the hook are alone on their letters in Z32. In other words, count how many of positions 10, 29 and 8 have a letter occurring exactly once in Z32. N can take any of these h letters or one of the r − 1 remaining fresh letters. The [two forbidden triples](rotations.md) rule out a merger with two of the three. The other pair exclusions rule out all remaining occupied letters.
4. Let **t** count the distinct letters at Z32 positions 1, 2, 6 and 10, plus the distinct letters disallowed by these three extra tests. Add the letter at 27 if it appears at 28, 30 or 31. Add the letter at 29 if it appears at 30 or 31. Add the letter at 8 if it appears at 3, 4, 5 or 7. Count the union without duplicates. These are exactly the letters K cannot use, apart from the circle's letter. The tests are the pairs and minimal triples involving K in [the conflict list](results/conflicts.txt). None involves both N and K. K therefore has 25 − t choices regardless of N.

When r is positive the exact number of 13-letter strings extending the proposal is

**r × (r − 1 + h) × (25 − t)**.

For example, if Z32 uses 24 or fewer letters, the projected test in step 1 is sufficient. If it uses 25 letters, at least one of positions 8, 10 and 29 must be a unique letter. At most seven letters can enter t. A compatible Z32 therefore always leaves at least 18 Z13 strings. Both the minimum of 18 and the maximum of 9,702 are attained. The mean among extendible Z32 strings is 1,236.24. None of these counts requires the completions to be meaningful.

## How the count was checked

The [program](../src/reverse.cpp) accepts a proposed reading on the command line. With no argument it produces [the full distribution](results/reverse.tsv). The columns report r, h, the choices for K, the product above and the number of Z32 strings meeting the projected test. When r is zero, the K and completion columns are set to zero.

The [enumerator](../src/reverse.hpp) partitions the five shared signs and the three Z32 repeats. The other 21 signs each appear once. For each additional sign it records how many letters are used and which of the original groups still admit N and K. A group made up entirely of these new singletons can always take K and never N. The [pair and triple criterion](rotations.md) means each new sign's effect on the original groups can be tested separately. The calculation counts named letters and uses arbitrary-precision arithmetic.

I checked the projected total against a separate direct key count on the shortened Z13. Multiplying each row by its completion count and summing reproduces the [full joint key count](rotations.md) exactly. The [tests](../tests/reverse.cpp) also compare individual scores with all 17,576 direct assignments to the three private signs across randomly completed Z32 patterns.

An independent inclusion-exclusion count provides a check on the two boundary cases. Extract the number of assignments using every one of q letters from the count with at most q available, by summing over subsets of available letters with alternating signs. This finds 1,746,473,836,981,822,035,178,291,200,000,000 projected assignments using all 26. For q = 25, exclude any assignment with a pure M, hook or crosshair by a second inclusion-exclusion over those three events. To force j of them pure, assign them distinct letters and delete the corresponding signs and letters before counting the rest. Multiply by 26 choices of the one unused letter. This leaves 376,952,495,800,427,021,524,008,960,000,000 further failures. Subtracting both counts gives the same result as the program.

## Real text

| Source | Matches the Z32 repeats | Fits a rotation in Z32 | Also allows some Z13 | Fraction of rotation fits retained |
| --- | ---: | ---: | ---: | ---: |
| [Books](results/books-reverse.tsv) | 2,236,872 | 292,179 | 14,434 | 4.94% |
| [Speeches](results/speeches-reverse.tsv) | 1,060,018 | 125,971 | 5,781 | 4.59% |

These are distinct [corpus windows](joint.md). There is no requirement for the 13-letter completion to be in the corpus in this table. Requiring both texts to come from ordinary writing makes a different test. The historical ciphers show imperfect cycling, so this filter can discard real readings.

## Allowing mistakes

A break means an occurrence of a plaintext letter uses a different sign from the required next one. The next step continues from the observed sign. The fixed sign values still apply everywhere. For each bound, count Z32 strings fitting that many breaks by themselves, then ask how many have some Z13 completion within the **same total budget across both messages**.

| Breaks allowed | Book strings | With a Z13 completion | Speech strings | With a Z13 completion |
| --- | ---: | ---: | ---: | ---: |
| 0 | 292,179 | 14,434 (4.94%) | 125,971 | 5,781 (4.59%) |
| 1 | 1,445,171 | 180,934 (12.52%) | 665,591 | 79,218 (11.90%) |
| 2 | 2,161,836 | 779,616 (36.06%) | 1,022,473 | 353,477 (34.57%) |

With at least two unused letters, minimizing breaks on Z32 and the shortened Z13 is exact. Deleting the three private signs can only reduce the number of breaks. Conversely, give one unused letter to the circle and another to N and K. Their projected sequences are `000` and `NKN`, which need no breaks. All the real-text windows above have at least five unused letters.

For an individual proposal the program also counts the completions requiring exactly one or two breaks. For each plaintext letter try all eight subsets of the private signs, computing that letter's minimum number of breaks. Combine the 26 choices by dynamic programming, keeping only disjoint subsets and grouping costs of three or more together. [Tests](../tests/reverse.cpp) compare this method with direct assignment of all three signs.

The converse is especially fragile. Every one of the 255 strict Z13 partitions fits some Z32 with at most one break. A rejected partition must contain one of [the two forbidden triples](rotations.md). They cannot both occur, since the crosshair and M cannot share a rotation in Z13. In the offending group, remove the one Z32 transition from the hook to the other shared sign. No other conflict remains. Thus **one broken turn erases all of the additional exclusions on strict Z13 readings** when the number of signs per letter is free.
