# How many Z13 readings does Z32 actually eliminate?

**Every eligible Z13 reading with seven or eight distinct plaintext letters has at least one compatible Z32 completion.** The statement assumes the [fixed rotation model](rotations.md) in printed order, with a fresh start for each letter in June. It holds both with freely chosen numbers of homophones and with the per-letter counts of either solved key. A completion need not be readable English.

A homophone here is one of several signs representing the same letter. The historical profiles keep the number of signs per letter but let the identities of those signs change. Letters absent from a solved key get zero signs in that profile. This is a sensitivity test. Neither solved profile is known to apply in 1970.

| Signs per letter | Distinct Z13 strings before adding Z32 | With at least one Z32 completion | Excluded | Fraction excluded |
| --- | ---: | ---: | ---: | ---: |
| Freely chosen | 129,392,640,000 | 128,970,316,800 | 422,323,200 | 0.3264% |
| As in Z408 | 1,181,811,642 | 1,179,219,690 | 2,591,952 | 0.2193% |
| As in Z340 | 77,193,696 | 76,473,480 | 720,216 | 0.9330% |

These are counts of different **13-letter strings**. Each is counted once regardless of how many 32-letter continuations it allows. Counting compatible full keys answers a different question. Word frequency, names and grammar play no role in this table.

## Requiring both historical profiles

The same Z13 text sometimes fits both profiles, with a separate extension permitted for each. The [Lean statements](../src/Zodiac/Capacities/Statements.lean) define this intersection. They apply the profile test to the Z13 groups and ask for an extension to Z32 under free cycle lengths. The fixed-capacity completion argument below is separate. Requiring a single full key to have two different sizes for the same letter would make no sense.

There are **1,930,448** such texts before adding Z32 and **1,858,524** afterwards. The [intersection proof](../src/Zodiac/Capacities/Shape.lean) shows that testing both profiles on one Z13 assignment gives exactly the same set as intersecting the two sets of readings. The [counting proof](../src/Zodiac/Capacities/Binding.lean) partitions by the sets of signs that share letters. Each reading is in just one part and its distinct letters are counted without replacement. The [final computation](../src/Zodiac/Capacities/Census.lean) checks all eight totals in the kernel using the two solved key files as input.

The [support proof](../src/Zodiac/Capacities/Support.lean) gives the exact possibilities for each sign that returns in Z13, after requiring an extension.

| Z13 sign | Possible letters in the intersection |
| --- | --- |
| A | C G L M O S V |
| N | C G L M V |
| Circled mark | C G M V |
| M | C G L M V |

The table gives marginal possibilities. Arbitrary combinations need not work. For instance, grouping N with the crosshair, K and the hook would permit a four-sign cycle for O or S in Z13 alone. It fails the [shared order test](rotations.md). Each entry still listed has a witness. The two profiles come from separate ciphers. No historical clue requires both. This is a test of robustness to a model choice.

## Why seven and eight always survive

The [two forbidden triples](rotations.md) each require three different Z13 signs to represent a single letter. With eight sign types, such a merger leaves at most six distinct letters. Any Z13 key using at least seven letters avoids both triples. The argument below shows that it always has enough room to finish Z32 under either historical profile.

For unrestricted group sizes, assign distinct letter names to each surviving partition of the eight signs. With k groups the multiplier is 26 × 25 × … × (27 − k). For example, the 16 seven-group partitions each allow 3,315,312,000 assignments. All 16 survive the second cipher. Most strings come from partitions with many groups. This explains why eliminating 25 of 255 partitions eliminates only 0.3264% of strings.

For a fixed profile, any group containing a repeated sign has completed a turn in Z13. Its size must be exactly the number of signs for its plaintext letter. A group without a repeat can use a letter with more signs. The [counter](../src/inventory.cpp) assigns each group a different letter with sufficient capacity and keeps the same count after adding Z32 if the two triple tests pass. See [the counts by number of distinct letters](results/inventory.tsv).

## Constructing a full extension

The sufficiency of the triple test with fixed capacities needs a little care. The missing signs of a partly seen cycle might have to appear in Z32. This construction always supplies them.

1. A group with no repeated Z13 sign is a subset of `E z K [` in that order. Its Z32 projection is a subsequence of `[ E z`. If it contains the hook and either E or the crosshair, complete the rotation by putting its remaining signs after the hook and before E or the crosshair in Z32. At most five are needed. Use as many as needed from the Z32-only singletons `8 ? T G X`, in order. There can be only one group containing the hook. For all other partly seen groups, the extra signs can remain unseen.
2. Set aside three unused plaintext letters with one, two or three signs each. Z408 has 16 such letters and Z340 has 13, so at least five are left after using at most eight for Z13. Assign them separately to the three repeated Z32 signs C, the open triangle `9` and O. Fill out their rotations, if necessary, with zero, one or two intervening Z32-only signs from `J |`, `# R` and `k f` respectively. Each indicated pair occurs inside its designated return gap. None overlaps step 1.
3. The remaining Z32 signs each occur once. Assign them in printed order to unused letters up to their capacities. There are at most four open groups in Z13, so its letters can consume at most eight slots plus the four largest surpluses above one. That is at most 23 of 54 slots for Z408 or 26 of 63 for Z340. At least 31 slots therefore remain for the 24 Z32-only signs. Step 2 fills exactly the capacities it reserves. Any unused tail of an open rotation can stay unseen.

This proves existence without a language model. It also specifies a potential test if a reliable fragment of Z32 is ever recovered. For example, if the hook and E alone among Z13 signs represent one letter with seven homophones, five additional signs for that letter must intervene between positions 8 and 27 of Z32.

I independently checked the count by constructing the needed rotations, including the extra Z32 signs, for the allowed capacity choices. The property test in [tests/inventory.cpp](../tests/inventory.cpp) compares the assignment calculation with direct enumeration of named letters.
