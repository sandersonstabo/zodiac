# How many joint readings remain?

Assume the printed order in both messages, one uppercase letter per sign shared across the messages and a common rotation of signs for each letter, with a fresh starting point allowed in either message. These assumptions define the model being tested. No assumption about English, authorship, or a real key follows from the count.

**Even a correct 13-letter reading and a correct placement of both unit words leave at least 8,538,327,107,784 different Z32 strings**, provided that the fixed information is consistent at all. The result permits either direction for each word. A [real book example](word-edits.md) with only one permitted repair and placement leaves over 139 quadrillion strings. This is why independent predictions about the remaining letters matter.

## The smaller set of choices

The [earlier counter](rotations.md) fixed eleven signs before treating the remaining ones independently. [Lean now proves](../src/Zodiac/Catalog/Statements.lean) that the ten signs `AENz0KM[CO` suffice. They are the eight different Z13 signs and Z32's C and O in our [transcription](../data/sources.md). The other 22 signs include the repeated 9 at positions 2 and 32. Its two copies still get the same letter.

Here is the precise sense of independence. Take a proposed group of signs for a single letter. Check its restriction to the ten signs. Then check the group formed by that restriction and each additional sign, one at a time. If each check passes, the whole group has a legal rotation. Repeat for each plaintext letter. This statement concerns legal keys. It does not say that the probabilities of letters in English are independent.

The [catalogue](../src/Zodiac/Catalog/Statements.lean) lists 18 maximal cycles. A group is legal exactly when it sits inside one of these cycles as a set. The cycles supply witnesses for both ciphertexts. Conversely the [exhaustive reduction](../src/Zodiac/Catalog/Cover.lean) checks all 1,024 subsets of the ten signs. For every subset that passes the internal restrictions, all individually available signs together fit inside one listed cycle. There are exactly 137 minimal forbidden pairs and 27 minimal forbidden triples. [Extremes](../src/Zodiac/Catalog/Extremes.lean) checks the maximality of the cycles and that deleting any member of a forbidden set makes it legal.

[Split](../src/Zodiac/Catalog/Split.lean) also proves a minimality result. Each forbidden set must have at most one sign outside the chosen set. Otherwise that forbidden set would pass every single addition. Ten disjoint pairs drawn from forbidden sets force at least ten choices. L and W belong to none of those ten disjoint pairs, and each shares a forbidden set with every one of the ten designated signs. Leaving out any designated sign therefore forces both L and W in addition to the ten choices. **Every working set of ten or eleven contains the specified ten.** This is a minimum for this test of one letter at a time. It is unrelated to how many signs a human writer needed to remember.

## Counting the strings

[Product](../src/Zodiac/Grid/Product.lean) allows any consistent set of assigned signs containing the ten. For each other sign, count the letters whose existing group can include it. Multiply those counts. Every resulting assignment extends the known letters, and distinct assignments give distinct Z32 strings because every sign outside Z32 was fixed.

For the [book example](../src/Zodiac/Grid/Control.lean), the fixed Z13 reading is `EEFFOCOROTFER`. RADIANS begins at 10 and INCHES at 23. Thirteen signs remain free.

| Signs | Letters still available per sign |
| --- | ---: |
| `9`, `P`, `W` | 20 |
| `J`, vertical bar, `#`, `G`, `X`, `6`, `F`, `D`, `V` | 21 |
| `k` | 22 |

The exact product is 20³ × 21⁹ × 22 = **139,793,288,198,256,000**. The totals count strings, regardless of how many cycles generate a string. An independent enumeration checked every subset of the 13 free signs separately for each of the 26 letters.

## A bound for all placements

[Multiplicity](../src/Zodiac/Multiplicity/Statements.lean) gives a separate general lower bound. It needs only one witness key for the specified letters. Freeze Z13 and the two words, then discard other assignments. There are at most eight different letters fixed by Z13 and nine by the words. At least nine letters are therefore unused. Choose distinct unused letters for any remaining Z32 repeats from C, 9 and O.

For the other unassigned signs, avoid letters occurring twice or more in Z13, of which there can be at most six, and all three letters on the repeated Z32 signs. Each remaining sign has at least 17 choices. Its letter class now contains only singletons in Z32, with at most one occurrence in Z13. It can follow the Z32 order without contradicting a transition in Z13. Different choices change visible letters.

With g free repeat signs and f free singleton signs this construction gives at least 9 × 8 × … × (10 − g) times 17ᶠ readings. The first factor is 1 when g is zero. [Uniform](../src/Zodiac/Multiplicity/Uniform.lean) checks all 420 pairs of word intervals, accounting for the lengths in either order. The orientations do not change the covered signs. The smallest bound is 9 × 8 × 17⁹. The bound can be loose. It excludes choices that are actually allowed and does not assume that the placement giving the smallest bound is feasible.
