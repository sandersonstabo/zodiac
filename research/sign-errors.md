# What four wrong signs would predict

Under the [common cycle model](rotations.md), a particular proposed Z13 reading and two words suggested by the [July postscript](https://www.zodiackiller.com/LL5HR.html) predict **exactly four letters** of Z32 that survive all minimum-error placements. Positions 8–10 must read UAN and position 29 must read R. They come from the hypothesized reading of the hook, A, M and crosshair in Z13. Counting these same letters as independent evidence for the hypothesis would be circular.

The [short proposal](https://www.history.com/articles/the-zodiac-ciphers-what-we-know) is the fictional magazine mascot’s name, written ALFREDENEUMAN. The assumptions include two intact words, RADIANS and INCHES, in either order with no overlap. They may start anywhere in the 32 letters. These are hypotheses about the text, with no inference about a person or a physical location.

## Two different ways text can go wrong

Both messages share one key. Each letter cycles through a list of distinct signs, with a fresh choice of starting point in each message. For a **spelling change** the transmitted letter can differ from the guess, while the written sign belongs to the transmitted letter. For a **sign error** the intended letter still consumes its normal slot, but a different sign was written there. The [solved Z408 example](lapses.md) motivates separating these mechanisms.

| Order | Nonoverlapping placements | Fewest spelling changes only | Fewest sign errors only | Placements reaching four sign errors |
| --- | ---: | ---: | ---: | ---: |
| RADIANS first | 210 | 5 | 4 | 2 |
| INCHES first | 210 | 6 | 4 | 17 |

The [earlier proof](repairs.md) permits spelling changes in the short text or either unit. This proof instead fixes those letters and counts all changes to the 45 written signs, including signs outside either unit. No gaps or rearrangements are allowed. These results do not bound a mixture of spelling and sign errors.

## Why four changes are necessary

1. Sign N at Z13 positions 3 and 11 would have to represent both F and M. At least one of those two signs is wrong.
2. The two A letters of the short guess both have sign A. Unless one sign changes, this must be a one-sign cycle for A. The two A positions in RADIANS cannot both have the sole A sign of Z32.
3. The two N letters of the short guess both have sign M. Unless one changes, both N positions across the proposed words would require the sole M sign of Z32.
4. The three E letters of the short guess all have the circled sign transcribed as `0`. Z32 contains no such sign, yet INCHES requires E.

The four sets are disjoint. At cost four every set uses its entire allowance, leaving no extra change elsewhere. This fixes six short sign readings. Matching the resulting assignments to both words leaves 23 placements in the first order and 25 in the other. The remaining check uses the order of the signs. If two different signs share a letter, their subsequence must alternate. Even one doubled sign in the pair projection eliminates that choice. This cuts the two counts to 2 and 17.

## Exactly which positions can change?

Use one-based positions within each message. The three mandatory short changes choose one position from each pair 1 or 12, 3 or 11, and 8 or 13. The fourth change links the middle circled sign at Z13 position 7 to the letter E of INCHES in Z32.

| Start of RADIANS | Start of INCHES | Fourth change | Number of placement and position sets |
| --- | ---: | --- | ---: |
| 15 or 16 | 23 | Z32 position 27 | 16 |
| 11–20 | 2 | Z32 position 6 | 80 |
| 17–20 | 11 | Z32 position 15 or Z13 position 7 | 64 |
| 18–20 | 12 | Z32 position 16 or Z13 position 7 | 48 |

Every combination in the table is attainable. The sum is 208, counting a placement and the set of changed positions once, regardless of the key or the replacement signs. When a Z32 sign changes it must become the circled sign. When Z13 position 7 changes it must become the observed sign at the E of INCHES. The proof permits extra symbols in its lower bound. The constructions use only signs found in one or both messages and letters A through Z.

For the order in the postscript, the long change is particularly demanding. The [June letter](https://www.zodiackiller.com/PLHR.html) shows an E at position 27, the tenth symbol on the second line. It is visually unlike the circled marks in the [April letter](https://www.zodiackiller.com/MyNameIsLetter.html). A mistaken key choice is conceivable, but the images give little reason to suspect an accidental transcription of one as the other.

## What remains undecided?

The two forward placements force these patterns. Each dot is a letter that can vary.

```text
H......UAN....RADIANS.INCHESR...
H......UAN.....RADIANSINCHESR...
```

The [full table](results/misprint/forced.tsv) includes the other order as well. Two placements force 18 letters, fourteen force 19 and three force 20. For each placement the proof supplies two examples that differ at **every** dot. Individual freedom does not imply the dots can be chosen independently. Across all placements the only common letters are the four given above. The examples use arbitrary filler in the free positions. No English continuation or historical fit has been established.

## Lean checks

[Classification](../src/Zodiac/Misprint/Statements.lean) states the primary result. [Charges](../src/Zodiac/Misprint/Charges.lean) and [Minimum](../src/Zodiac/Misprint/Minimum.lean) prove the disjoint cost bound. [Restriction](../src/Zodiac/Misprint/Restriction.lean) connects the finite screen to arbitrary keys and arbitrary sign errors. [Circle](../src/Zodiac/Misprint/Circle.lean) identifies the boundary cases. [Certificates](../src/Zodiac/Misprint/Certificates.lean) checks explicit constructions in eight batches. [CompletePatterns](../src/Zodiac/Misprint/Classification.lean) proves both directions of the position classification.

[Completions](../src/Zodiac/Misprint/Completions.lean) proves the simultaneous differences at all free sites. [Common](../src/Zodiac/Misprint/Common.lean) proves the intersection. The [table check](../src/Zodiac/Misprint/Table.lean) reads the TSV and proves exact character equality with the calculated rows. See [proof verification](proofs.md) for the commands.

## What the free sites cannot say

[OnlyE](../src/Zodiac/Misprint/UniqueLetter.lean) proves an extra restriction across all 19 placements and all completions. **The E in INCHES is the only E in the long reading.** Even in the cases where Z13 position 7 is changed, the three Es in the short text use at most two signs. The only candidate besides the circled sign in those cases occurs just once in Z32.

[MissingSigns](../src/Zodiac/Misprint/Absent.lean) also excludes D as the value of any repeated corrected sign in Z32. At least one of F and M has the same restriction. The reason is [general](../src/Zodiac/Slots/Absence.lean). If a sign occurs in the cycle for the first message but is absent in the second, the second cannot traverse a full period for that letter. It cannot repeat any member of that cycle. Repeated plaintext letters remain possible through distinct signs.

One interpretation of the fixed UAN is YOU AND from positions 6 to 11. [Continuation](../src/Zodiac/Misprint/Continuation.lean) proves that reading YOU there already forces the two forward placements. The O-shaped sign at 6 repeats at 14, so Y must appear again. Both patterns below are attainable, using only observed signs. The added D is a hypothesis. Dots are individually unspecified and remain subject to the cycle and key rules.

```text
H....YOUAND..YRADIANS.INCHESR...
H....YOUAND..Y.RADIANSINCHESR...
```

An ordinary phrase can fit a few of the exposed letters. That alone does not explain the rest of either line. A fluent reading requiring another E would exceed the minimum or change an assumption.

## How many different completions?

[Lower](../src/Zodiac/Freedom/Counts.lean) gives at least **512,000,000,000 different long strings for each of the 19 placements**. [Phrases](../src/Zodiac/Freedom/Counts.lean) still gives **1,280,000,000 per forward placement with YOU AND added**. These count different readings with the same corrected signs within each family. They use only the original sign inventory and uppercase letters. They say nothing about how many readings would make sense as English.

The [construction](../src/Zodiac/Freedom/Families.lean) starts from a specific four-correction witness. It chooses 20 letters which each occur at most once in the short reading and whose entire collection of long signs has no repetitions. [Reassignment](../src/Zodiac/Freedom/Reassign.lean) proves that the uncommitted signs within that collection can be moved among those letters at will. Their projections remain valid fragments. Nine independently movable signs give the first bound, seven the second. [Index](../src/Zodiac/Freedom/Index.lean) proves injectivity from the stated finite ranges into the resulting readings. No multiplication by the number of placements or the number of error patterns is assumed.

The [exact count](completion.md) now covers the entire family of uppercase readings and removes overlaps between placements. The earlier explicit injections still give lower bounds when the corrected signs are held fixed.
