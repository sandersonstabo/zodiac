# The two unit words under a common rotation

The [July postscript](https://www.zodiackiller.com/LL5HR.html) suggests testing two unit words. It does not say either word occurs verbatim. This test adds the [fixed rotation assumption](rotations.md) to the earlier [word placement test](clues.md). Reset each letter's starting point at the message boundary.

## Conditional deductions verified in Lean

Take RADIANS and INCHES in that order with any amount of room before, between and after. There are 210 placements. Only 49 pass the basic symbol and two-sign rotation checks. In the other order, 70 of 210 pass. A passing mask still needs a key. Among the nine distinct letters in the words, only the following can remain under the necessary restrictions proved in [UnitExclusions](../src/Zodiac/Clues/Exclusions.lean).

| Repeated Z13 sign | RADIANS first | INCHES first |
| --- | --- | --- |
| A | C E H R | C N S |
| N | C E H R | C E H |
| M | R | C E H |
| Circled mark | None | None |

This gives a shared exclusion in both orders. **No repeated Z13 sign can represent A, D or I** if both words are intact. The result does not depend on a proposed name or where either word begins. It permits other plaintext letters outside the words. A sign that repeats in Z13 cannot be in the same cycle as a new sign that never appears in Z13. Projecting onto the pair would leave a double in the first message. Several extra conflicts are ruled out by Z32 itself and the hook restriction.

[NeumanRotation](../src/Zodiac/Clues/Witness.lean) measures the cost of the proposed short string ALFREDENEUMAN at fixed lengths. It counts every disagreeing letter of the short reading and the two words, leaving the rest of Z32 free. The fewest possible changes are five in postscript order and six in reverse order. The INCHES suffix alone costs five, compared with [three under direct substitution](proofs.md).

The [lower bound](../src/Zodiac/Clues/Cost.lean) takes the first observation and finds a conflicting partner. If found, discard both and charge one mismatch. Otherwise discard only the first. This gives disjoint pairs, so every charge requires a different error. It need not find the largest possible set. The proof checks all placements, and explicit cycles and keys attain each minimum. In the first case a witness starts the words at positions 5 and 23. Its other letters illustrate feasibility only.

## Spelling sensitivity

The C++ test permits changes anywhere in the observed readings. When a supplied candidate has length off by one, try each possible gap at cost one. Keep at most one such gap per side and allow no gaps for equal lengths. The rotation still has to work with every sign. A missing or unconstrained plaintext character leaves that occurrence of the sign in place. In total 1,368 of the [4,833 supplied or generated short strings](historical-screen.md) admit a shared rotation without fitting any specific long reading.

| Long requirement | Exact short strings | At most one change | At most two | At most three |
| --- | ---: | ---: | ---: | ---: |
| Both words in postscript order | 5 | 49 | 295 | 894 |
| Same, allowing changes only on the short side | 5 | 27 | 127 | 280 |
| Same, allowing changes only on the long side | 5 | 36 | 214 | 562 |
| Both words in reverse order | 5 | 43 | 292 | 881 |
| Both in postscript order, INCHES last | 0 | 1 | 10 | 167 |
| INCHES last by itself | 1 | 8 | 350 | 1,340 |
| 47,724 full phrases in postscript order | 0 | 0 | 0 | 1 |
| 47,724 full phrases in reverse order | 0 | 0 | 0 | 0 |

Each column counts distinct short strings with at least one partner. The single three-change full phrase match comes from the generated spellings and spends all three changes on Z32. None of the narrower 67 strings fits both words in postscript order within two changes, even without the rest of the phrase. The five exact short strings in the first row yield 20 pairs spanning just four masks. Four are variants of one mechanically generated form. These comparisons give no basis for identifying an individual.

## How often would that rule reject a known answer?

For each [solved text](../data/sources.md), split every consecutive 45-position excerpt after position 13. Repeat with 2,000 sampled pairs of disjoint excerpts separated by at least one position, in either order. Count a success when the literal decoded letters of both excerpts can be reproduced with one cycle per letter, freely resetting between excerpts. Upper bounds in the table permit reassigning signs, so they give the most favorable costs for this model. Conventional spellings are the [editing hypotheses](../data/solutions/edits.tsv). The printed Z340 control uses the same actual key before undoing the transposition, so conventional prose is inapplicable.

| Source | Adjacent exact | Adjacent within two | Separated exact | Separated within two |
| --- | ---: | ---: | ---: | ---: |
| Z408 | 142 / 346 | 238 / 346 | 695 / 2,000 | 1,255 / 2,000 |
| Z340 in reading order | 0 / 296 | 0 / 296 | 7 / 2,000 | 47 / 2,000 |
| Z340 in printed order | 23 / 296 | 94 / 296 | 120 / 2,000 | 578 / 2,000 |

These are overlapping observations. The solved samples have different repeat patterns from Z13 and Z32. In the [77 planted examples](coupling.md) that do use the short cipher profiles, the generator assigns signs with a common key but does not follow a rotation. Every pair fails within two changes. A spelling allowance cannot make exact cycling a safe universal filter. Even true solutions could fail it.

## Reproduction and evidence

Run `build/repairs build/inputs` for the [raw counts](results/repairs.tsv) and `build/repairs --calibration` for the [known-text trials](results/repairs-calibration.tsv). The count columns give exact minima at each cost. The table above accumulates them. The calibration uses 7 to mean above six or outside the one-gap family. The adjacent and separated samples use one-based starts. For planted rows i is the one-based trial number and j is unused.

The [search](../src/rotation/edits.hpp) branches on conflicts. It discards every observation for one sign and value implicated in the conflict, charging each occurrence. A locked side cannot be discarded. Remaining cycles are tested on their full projected sequences. Unassigned signs that repeat across the combined texts can each use a fresh letter, and singletons can share one more. When too few letters remain the search tries explicit assignments. A [second pass](../src/rotation/reading.hpp) constructs a full key for each accepted improvement in a joint comparison and verifies its rotation and cost. [Tests](../tests/rotation/edits.cpp) compare to unrestricted key search on small examples, including independently varied gaps and locks. The Lean proofs cover the deductions and three specified minima. The larger catalogue and calibration counts come from C++.
