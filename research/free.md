# Predictions made by I AM NOT ONLY MAN

The [candidate](competition.md) has 13 letters after dropping spaces. Under any fixed substitution [Lean proves](../src/Zodiac/Only/Closest.lean) a lower bound of two discrepancies. The first and twelfth signs coincide. The three copies of the circled sign demand O, O and L. There are exactly two nearest decoded strings, with the following changed cells counted from one.

| Z13 output | Cells changed | Fewest skips with both units |
|---|---|---:|
| AAMNOTONOYMAN | 1, 9 | 5 |
| IAMNOTONOYMIN | 9, 12 | 4 |

[A proof with witnesses](../src/Zodiac/Only/Witness.lean) establishes the bounds. Allowing four skips fixes the eight assignments in [transcription notation](../data/sources.md). A, E, N, z, 0, K, M and [ represent I, A, M, N, O, T, N and Y respectively. INCHES must start at cell 9. RADIANS must start at a cell r between 15 and 20 inclusive.

[Further predictions](../src/Zodiac/Only/Predictions.lean) hold in every such completion. Neither O nor M can occur in the long plaintext. I occurs exactly at 9 and r+3. N occurs exactly at 10, r+5 and 29. The I and N rotations spend one and two skips on Z13 respectively. S spends the remaining skip in Z32. There are exactly three broken transitions altogether. An independent strong reading that violates any of these would contradict at least one of the assumptions.

## Counting all complete texts

The [necessary and sufficient rule](../src/Zodiac/Free/Statements.lean) is a convenient way to test a proposed key without guessing a cycle order.

* Obey the short assignments and both units with all letters in A–Z.
* Use I, N, M, O and S only as already required. In addition k can represent S if r differs from 20.
* C cannot stand for A or T. The sign 9 cannot stand for T.
* Each of L, P and W must represent a different letter from C. The three may coincide with one another.

The [equivalence proof](../src/Zodiac/Free/Quiet.lean) and [counting proof](../src/Zodiac/Free/Count.lean) allow all unused letters and count equivalent key orders just once per long reading. With the placement fixed, C has 19 possibilities at starts 15 through 19. Its value constrains L, P and W. At start 20 the units already assign C to S.

| Start | Distinct readings at that start |
|---|---:|
| Each of 15 through 19 | 19 × 20 × 21⁷ × 22 × 20³ = 120,456,801,622,080,000 |
| 20 | 20 × 21¹² = 147,116,550,227,732,820 |

Shifted copies of RADIANS conflict at overlapping letters, so the sets are disjoint. This gives **749,400,558,338,132,820** long texts. It leaves substantial room for accidental language matches. The [next experiment](surroundings.md) measures the whole mass of these sets, including unpromising fills.
