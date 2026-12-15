# What a shared rotation would force

**Two restrictions account for every Z13 grouping lost when Z32 is added.** In the shared-rotation model, if the hooked sign and the capital N represent the same letter, neither M nor the crosshair can represent that letter. This result holds for all five ways to classify the three circled marks. It gives a concrete check on a proposed key.

## Assumptions and notation

Use the [canonical sign names](../data/sources.md). Each sign represents one letter. Several signs can represent the same letter. For each letter, cycle through its signs in a fixed order, advancing one step every time the letter occurs. Read each cipher in printed order. Allow a fresh starting point per letter in the second message. A grouping describes which signs represent the same letter, before assigning letter names. Count a mapping once even if several rotations realize it.

This is a restrictive model. The [Z340 solution paper](https://arxiv.org/abs/2403.17350) describes strong cycling in Z408 and less orderly choices in Z340. Changing the sign inventory, permitting skipped turns, or rearranging the printed symbols can change the conclusions.

## A proof by crossing out signs

Erasing some signs from a cyclic sequence leaves a cyclic sequence on the remaining signs. Look at the two proposed groups below and cross out everything else. Here `[` denotes the hooked sign and `z` denotes the crosshair.

| Signs assigned the same letter | Z13 after erasing other signs | Z32 after erasing other signs |
| --- | --- | --- |
| N, M, hook | `NM[NM` | `[M` |
| N, crosshair, hook | `Nz[N` | `[z` |

Each Z13 line forces N immediately after the hook in that reduced rotation. Each Z32 line forces a different successor. Starting the second message elsewhere on the cycle cannot repair this. Adding further signs to the letter cannot repair it either, since we could erase them again.

This has a second consequence. Between two visits to the same sign every other sign for that letter must appear exactly once. In Z13, the only possible companions for N are `z K M [`, the signs appearing once between the two Ns and alternating with N throughout. K and M cannot both participate because M occurs twice after the only K. The only four-sign group containing N possible in Z13 alone is `NzK[`. The second exclusion removes it. **N can therefore belong to a rotation with at most three signs across the two ciphers.** This bound uses the canonical single circled sign. The group `NzK` attains it.

In both solved keys N means E. E has seven signs in Z408 and six in Z340. Under exact rotation, keeping that entire E inventory would already contradict Z13 alone. The argument permits N to mean E with a smaller inventory.

## Why these two exclusions suffice for the short message

There are 4,140 partitions of eight different signs. Of these, 255 fit Z13 alone. Exactly 230 also fit the projected Z32 sequence `[AMEz` with the starting points reset. The only new minimal conflicts using just Z13 signs are the two triples above, as an exhaustive enumeration of pairs and triples in [conflicts.txt](results/conflicts.txt) shows. The file lists **groups of signs**, so the order of signs on a line is immaterial.

Every surviving grouping extends to a full 26-letter mapping. Give C and O their own fresh letters. Group the open triangles with the 21 remaining private signs under a third fresh letter. Its projected sequence starts and ends with the triangle, so it fits a rotation. The [Lean proof and census](proofs.md) give the exact minimum for each canonical grouping. In 34 cases a single fresh letter suffices.

| Treatment of the three circles | Z13 partitions | With Z32 and fresh starts | With uninterrupted cycles |
| --- | ---: | ---: | ---: |
| AAA | 255 | 230 | 60 |
| AAB | 1,657 | 1,510 | 275 |
| ABA | 2,180 | 2,006 | 354 |
| ABB | 1,603 | 1,487 | 215 |
| ABC | 30,304 | 28,399 | 3,776 |

A, B and C here are abstract labels for like shapes. The last column assumes the cycles carry on across the message boundary without any unobserved steps. [Counts and ranks](results/circles.tsv) include each variant separately. [Treating the two hooked marks as different signs](results/hooks.tsv) removes both exclusions. All 255 canonical Z13 partitions can then extend with fresh starts.

## Counting complete keys

There are 32 distinct signs in the union of the messages. The following counts use 26 named plaintext letters, allow unused letters and include all 32 signs. A common sign always maps to the same plaintext letter. Extra unseen signs can be removed from every rotation, so allowing them optionally does not enlarge the set of feasible mappings on the observed signs.

| Restrictions | Exact number of mappings |
| --- | ---: |
| Direct substitution only | 1,901,722,457,268,488,241,418,827,816,020,396,748,021,170,176 |
| Each message cycles through its own signs for each letter | 421,741,740,200,625,000,000,000,000,000,000,000,000,000,000 |
| Same set for each letter, order may change | 6,538,290,084,066,860,554,036,106,230,787,035,054,080,000 |
| Same set and order, fresh starting points | 6,239,981,932,845,688,286,980,743,475,323,657,039,052,800 |

Sharing the set of signs per letter removes **98.45%** of the mappings available under separate sets. Sharing their order removes a further **4.56%** of what remains. The counts give all feasible mappings equal weight. They are not probabilities of authorship or of a real encryption method.

The distinction changes how we read the five-sign overlap. Among the 120 bijections of the shared signs in their fixed Z32 positions, only one permits more short-message groupings than the real order and two others tie it. When counting full mappings, **77 permit more and none tie**. The apparent advantage of the real order disappears. The [full table](results/rotation.tsv) is sorted by Z32 sign order, with one row per bijection.

## Why the complete count is exact

1. For one proposed plaintext letter, project each message onto its assigned signs. Join successive signs with directed edges. A rotation must give each sign at most one predecessor and one successor. Also, a closed loop cannot omit another sign of the same letter. These conditions suffice. Join the remaining paths into one cycle, or use the existing loop if it covers all signs.
2. For two messages, any failure has a witness of at most three signs. A conflicting predecessor or successor itself gives a pair or triple. If there is a proper closed loop without such a conflict, the two projected walks must be disconnected. Each walk is connected, so one walk alone went around the loop and repeated a sign. Pair that sign with a sign outside the loop in the other walk. Their projection already fails. For one message a pair suffices, since any two signs for one letter must alternate. If all pairs alternate, every return to a sign encloses each other sign exactly once.
3. There are 137 forbidden pairs and 27 further minimal triples. Twelve pair restrictions already hold within Z13 and 26 within Z32. The remaining **99** follow from a sign repeating in one message while another sign is absent from it. Four Z13 repeats exclude 24 Z32-only signs each. Three Z32 repeats exclude three Z13-only signs each. Six pairs are counted twice, giving 96 + 9 − 6 = 99. These 99 exclusions survive transposition because they depend on counts alone. In particular, the circled sign can only stand alone in the printed Z13 rotation. Its two return gaps contain different single signs, K and M. Its letter would therefore be absent from Z32.
4. Use the eight Z13 signs and three Z32 repeats as the 11-sign core. Exactly 968 core partitions are feasible. Every other sign occurs just once in Z32 and never in Z13. Two such singletons cannot participate together in a minimal conflict. They cannot violate alternation with one another. In a triple with two such signs the Z13 projection contains at most one kind of sign, so it either already fails a pair test or places no transition constraint on the Z32 order.
5. For each core partition with m groups, assign the groups to distinct letters in 26 × 25 × … × (27 − m) ways. For each remaining sign s, let b(s) be the number of core groups it cannot join. Multiply by 26 − b(s) for each singleton independently, then sum over the 968 partitions. This includes the possibility that several singletons use the same previously unused letter.

The [counter](../src/keys.hpp) uses arbitrary-precision integers. I checked all 120 totals with an independent enumeration that first built forbidden pairs and triples by trying literal rotations, then assigned signs one by one subject to those conflicts. The [property tests](../tests/rotation.cpp) also compare the reduction to brute force over smaller alphabets and all cyclic orders.
