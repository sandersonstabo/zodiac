# What if the three circled marks are spaces?

The [Z13 solutions catalogue](https://zodiackillerciphers.com/wiki/index.php?title=Z13_Solutions) already lists this idea. Treating each circled mark as a space gives four letters, two initials and four more letters. The [comparison plan](separators-plan.md) specified the name tests and the exploratory Z32 placement before inspecting the matches.

There is a second interpretation with exactly the same effect on the other signs. Give the circled sign a value of its own, distinct from all letters. [Private](../src/Zodiac/Separators/Private.lean) proves for any chosen sign that erasing its occurrences and assigning it a private value give the same cycling test. It says nothing about whether a private sign means a space. A private plaintext **letter** would consume one of the 26 letters. In the tests here the spacers have their own values outside A–Z.

## How much does the pattern favor names?

The shortened cipher is `AENzKM[NAM`. The [Lean characterization](../src/Zodiac/Separators/Statements.lean) requires positions 1 and 9, 3 and 8, and 6 and 10 to agree. Different signs may share a letter. For example the third letter of the first word must equal the second letter of the last word, and the second initial must finish the last word.

Compute the total weight that satisfies each pairing, largest first. The model with birth and surname frequencies makes both initials independent draws from the starting letters of all given names in the birth sample. The uniform models draw from all 26 initials. Each uses 2,024 distinct four-letter given names. The 2010 and 1990 lists supply 9,211 and 5,438 distinct four-letter surnames respectively. The two census products have different reporting thresholds.

| Weights | Share passing | Rank of 3,150 | Rank of 288 with the same kinds of links | Rank of six with the identical endpoints |
|---|---:|---:|---:|---:|
| Birth records and 2010 surname frequencies | 0.006934% | 1,636–1,637 | 223–224 | 6 |
| Uniform, 2010 surnames | 0.010882% | 1,182–1,190 | 201–204 | 4 |
| Uniform, 1990 surnames | 0.011275% | 1,076–1,084 | 185–188 | 4 |

Under frequency weighting, even the weakest competing pairing of the exact same endpoints receives 1.12 times the observed weight. The test conditions on the four-part format, which was selected after seeing Z13. Two names and two initials drawn independently are a crude model of personal names. These ranks provide little reason to prefer this interpretation. They are not probabilities of authorship.

## Requiring both unit words

Try every nonoverlapping start in both orders. Hold the ten-letter text fixed and allow differences only among the 13 letters of the two proposed Z32 words. The percentage row uses the weight of all names passing the initial three equalities as denominator.

| Names | Substitution | Shared cycles before words | Exact shared cycles | Up to one change | Up to two changes |
|---|---:|---:|---:|---:|---:|
| Uniform 2010 | 1,371,370 | 988,975 | 30,168 | 131,387 | 376,787 |
| Uniform 1990 | 838,890 | 593,900 | 16,853 | 73,661 | 219,824 |
| Frequency weighted | 100% | 77.4563% | 5.5692% | 9.0220% | 50.3795% |

These are constructed strings. Many may be unused in real life. The public lists contain aggregate frequencies of individual names with no first-to-last linkage. All results retained here are aggregate.

## A seven-letter gap in Z32

The two O signs in the [transcription](../data/raw/z32.txt) occupy positions 6 and 14. Count from 1. Try RADIANS in positions 7–13 and INCHES anywhere afterward. The [July postscript](https://www.zodiackiller.com/LL5HR.html) provides the two words. It does not prescribe a start, require either word verbatim, or say that O means a space. This split would leave an uninterrupted 18-sign section after the second O. It would be odd as a regular word-spacing convention.

The gap maps the hook, A and M to A, D and I respectively. Thus the ten-letter text has to be `D p q r s I A q D I` where p, q, r and s are the values of E, N, z and K. Ordinary substitution permits all 13 starts. Perfect shared cycles fail every time at the initial I. M repeats in Z13. The return means that its entire cycle must already be visible between those two occurrences. None of the allowed starts in Z32 can be another I.

[EveryStart](../src/Zodiac/Separators/Witness.lean) supplies examples achieving one error for each start. The following stronger result holds for a **fixed** ten-letter reading, with no other choices left in Z13. It uses fresh cycle phases for the two texts, distinct signs within a cycle and separate private values for 0 and O. Other signs must use A–Z. No transposition or changes to RADIANS are allowed.

1. A reading can carry RADIANS precisely when q lies outside R, A, D, N, S, p differs from q, and none of p, r, s is I. There are 315,625 such texts among the 456,976 possibilities for p, q, r and s.
2. If q lies outside C, H, E, starting INCHES at 15 costs exactly one changed letter. This accounts for 270,625 texts.
3. If q is C, H or E, a one-error fit has to place that letter on the shared crosshair sign z at position 29. Its other conditions are given below. Every remaining reading from step 1 needs and admits exactly two changed letters.

| q | Only possible one-error start | Additional requirements beyond step 1 | Texts |
|---|---:|---|---:|
| C | 27 | r = C, s differs from S. If p is N, H or E then s also differs from p. | 573 |
| H | 26 | r = H and p = N | 25 |
| E | 25 | r = E, p = C and s differs from N | 24 |

**271,247 readings need one change and 44,378 need two.** [Classification](../src/Zodiac/Framed/Statements.lean) and [ExceptionalStart](../src/Zodiac/Framed/Classification.lean) quantify over every key. [Census](../src/Zodiac/Framed/Census.lean) counts distinct words. The proof checks the required conflicts in the sign cycles, constructs full keys for all permitted classes, then uses disjoint finite counts. The forced change at I is a mismatch. It is independent of any judgment about whether the replacement is a plausible misspelling.

| Name weights | Substitution | Base cycles and direct frame | Exact cycles | Up to one | Up to two |
|---|---:|---:|---:|---:|---:|
| Uniform 2010 | 1,144 | 750 | 0 | 375 | 375 |
| Uniform 1990 | 442 | 375 | 0 | 375 | 375 |
| Frequency weighted | 0.002036% | 0.001920% | 0% | 0.001756% | 0.001756% |

The middle column checks that the short text is compatible with cycles before adding the word clues and separately that the three pins match. It does not require that RADIANS fits the cycles. The apparent plateau at 375 reflects the spelling lists. The theorem rules out a general plateau.

## Checking the forced spelling change

For every one of the 270,625 early cases, hold NCHES at 16–20. [InitialLetters and InitialCount](../src/Zodiac/Framed/Initial.lean) prove that the first letter at position 15 can be **any uppercase letter except D, I and q**. There are 24 choices when q is I and 23 otherwise. In particular A and E always work. As historical comparisons, [one correction hypothesis](../data/solutions/edits.tsv) for Z408 reads ANAMAL as ANIMAL. Another reads E NOW in Z340 as I NOW. The letters might have changed during writing, encoding or transcription. Neither example alone establishes a word-initial spelling habit.

Even restricting a six-letter spelling to ANCHES or ENCHES therefore retains every early reading. The [August 1969 transcription](https://raw.githubusercontent.com/doranchak/zodiac-killer-ciphers/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/docs/letters/1969-08-04-examiner.txt) and [July 1970 transcription](https://raw.githubusercontent.com/doranchak/zodiac-killer-ciphers/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/docs/letters/1970-07-26-chronicle.txt) both have the standard spelling. There is no direct precedent in this sample for the proposed change.

## Reproduction

Use the [birth-name mirror](https://github.com/jsvine/babynames/blob/34f0fa95669f3806f43e540470a7b628906af950/data/name-counts.csv), [2010 census surname distribution](https://www.census.gov/topics/population/genealogy/data/2010_surnames.html) and [1990 surname list](https://www2.census.gov/topics/genealogy/1990surnames/dist.all.last) with the [name pool rules](names.md). Keep each four-letter spelling, ignoring sex, across 1900–1955 inclusive. In build/inputs/population, use births.csv for name-counts.csv, surnames.csv for Names_2010Census.csv decoded from the ZIP, and old.txt for dist.all.last.

Run `build/comparison build/inputs/population` for the [pairing weights](results/separators/comparison.tsv) and `build/transfer build/inputs/population` for the [unit tests](results/separators/transfer.tsv). Frequencies use exact integer products. The [pattern test](../tests/separators/pattern.cpp) compares all 3,150 counts to direct enumeration on a small weighted pool. The [transfer test](../tests/separators/transfer.cpp) cross-checks the projected placement conditions against an independent minimum-error solver on 2,048 inputs. The [proof checks](proofs.md) apply to the mathematical classification. They do not verify the historical data or turn these model assumptions into facts about the author.
