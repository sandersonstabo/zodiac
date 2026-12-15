# Counting the distinct four-correction readings

There are **341,571,238,890,152,992** distinct uppercase Z32 texts in this model when all corrected signs must be in the two printed messages. The [Lean statement](../src/Zodiac/Counting/Statements.lean) counts complete 32-letter strings. Two keys, two sets of corrections or two placements producing the same text contribute **one**.

| Conditions on the long message | Original signs only | Allow a new sign |
| --- | ---: | ---: |
| Both unit words, any allowed placement | 341,571,238,890,152,992 | 527,033,202,073,574,400 |
| Also YOU AND at 6–11 | 2,640,537,440,640 | 4,826,511,360,000 |

Both rows assume the Z13 proposal ALFREDENEUMAN, a shared substitution, one cyclic list of distinct signs per letter, independent starting points in the two messages and exactly four incorrect written signs across both messages. They use the [local transcription](../data/sources.md) with the three circles treated alike. The two literal words RADIANS and INCHES must occur in either order without overlap. All plaintext positions are in printed order. The [four-error proof](sign-errors.md) shows that four is minimal with these assumptions.

The numbers include nonsense. They cannot be interpreted as counts of English sentences or probabilities of any proposed reading. This calculation makes no historical assumption that four errors really occurred, that the name is genuine or that the July hint is a literal quotation. Relaxing spelling or rotation changes the question.

## Why the count is tractable

[Canonical and Characterization](../src/Zodiac/Completion/Statements.lean) concern all four-correction readings, including the cases where the error in the E cycle is in Z13. For counting Z32 texts one can always treat the E in INCHES as written with the circle. All other long signs are unchanged in this representation. A key on that sequence determines a complete text.

The shared anchors require UAN at 8–10 and R at 29. The printed E at 27 stands for L unless it was replaced. The E in INCHES is the only E in the long message. Every letter's sign sequence must be a fragment of repetitions of a list of distinct signs. D must have no repeated sign, and L has the same restriction when INCHES begins at 23. At least one of F and M must have no repeated sign.

[Restricted](../src/Zodiac/Completion/Inventory.lean) proves the exact additional inventory condition, in both directions. Z13's F and M would use the same printed N. They need two signs. If INCHES starts at 11 or 12, the canonical correction frees one original sign. Otherwise one of F and M must occur in the long text so its sign can be borrowed. This is also sufficient. The [construction](../src/Zodiac/Completion/Left.lean) uses the cyclic successors of A and M to fill the second A and N of the short proposal.

## A test that works beyond these ciphers

[PairCriterion](../src/Zodiac/Alternation/Equivalence.lean) proves a general equivalence. A finite sequence is part of a repeating cycle of distinct signs exactly when every pair of its different signs alternates after the others are removed. For example, ABCAB passes and ABCBA fails because removing C leaves ABBA. When there are no repeats one pass through the signs suffices. Otherwise the first returning sign must be the first sign of the sequence, and its return fixes one complete circuit. [The induction](../src/Zodiac/Alternation/Prefix.lean) rotates the circuit one position at a time.

For one ciphertext this reduces the assignment of signs to letters to pairwise exclusions. A conflict arises when deleting all but two signs makes two copies of one sign adjacent while the other sign occurs somewhere. Those two signs cannot share a letter. Two distinct signs each appearing once never conflict. The theorem for a single sequence does not automatically put both messages on the same cycle. The separate completion proof does that here.

In the corrected Z32 sequence the only repeated signs are C, 9 and sometimes O. Projecting any other sign together with 9 yields alternating signs. C conflicts with five distinct signs and, when repeated, O conflicts with 21. [Edges](../src/Zodiac/Counting/Edges.lean) checks all of these exclusions against the printed sequence for every allowed placement.

## Counting and removing duplicates

1. Enumerate the allowed letters of the repeated signs. Enforce the word clues and the exclusions between repeated signs and pinned signs.
2. For each unassigned singleton sign exclude E and the letters of its conflicting repeated signs. These excluded letters are all different. The [finite checks](../src/Zodiac/Counting/Trials.lean) and [degree proof](../src/Zodiac/Counting/Core.lean) verify this for every case counted.
3. Multiply the remaining choices over singleton signs and sum over the assignments of repeated signs. [Resolve](../src/Zodiac/Counting/Resolve.lean) proves there is a corresponding reading for every choice, that all readings occur and that distinct choices give distinct texts within a placement.
4. Where an F or M is needed, repeat the count with those two letters removed and subtract it. [Inventory](../src/Zodiac/Counting/Inventory.lean) proves this subtraction on the actual sets of readings.
5. A second occurrence of INCHES is impossible because of the unique E. The possible pairs of RADIANS starts are (11,18), (11,19), (11,20), (12,19), (12,20) and (13,20), all with INCHES starting at 2. There cannot be a third. [Intersections](../src/Zodiac/Counting/Intersections.lean) rules out every other coincidence. [Union](../src/Zodiac/Counting/Union.lean) discards the earlier label in each overlapping pair, removing 17,136,984 duplicates from the original-sign count and 48,729,600 from the enlarged-inventory count.

As a check by hand, take RADIANS starting at 11 and INCHES at 2. The sign 9 already stands for I. C has 22 choices, excluding D, E, L and R. Eight free singleton signs have 25 choices each. Three have 24 choices each because they conflict with C. With no inventory constraint the result is 22 × 25⁸ × 24³. Remove the readings without either F or M, numbering 20 × 23⁸ × 22³. This leaves 29,729,142,574,558,240 possible readings at this placement alone.

## Reproduction

The [total](../src/Zodiac/Counting/Total.lean) and [additional phrase](../src/Zodiac/Counting/Phrase.lean) proofs use the [kernel computations](../src/Zodiac/Counting/Numbers.lean) and the general [counting statement](../src/Zodiac/Counting/Statements.lean). See [the audit commands](proofs.md). No Python results are imported to prove the totals.

Run `python3 -m src.infill.constraints` from the project root for the [numerical table](results/completion/counts.tsv). The independent [reconstruction](../src/infill/witness.py) uses a proposed text to rebuild both corrected messages and directly checks the resulting key and cycles. The [tests](../tests/infill/test_constraints.py) sample every repeated-sign assignment, try alternate letters at unpinned signs and check a small intersection by exhaustive enumeration. Those checks test the Python implementation separately.
