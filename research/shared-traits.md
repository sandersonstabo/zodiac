# What carries over between ciphers?

The writer reused much of the symbol inventory. The two solved messages provide little evidence for copying the substitution key. Of 47 shared symbols, 42 change letters. The five stable assignments are P → I, k → I, N → E, D → N and l → A.

See [the joint Z13 and Z32 investigation](joint.md) for the rotation tests, corpus comparison and limitations.

The [order of first appearances](ends.md) also connects the short messages. Combining it with the 13 singleton columns of Z32 lets us [recover three covered letters in Z32](hidden.md) and, under specific positional assumptions, [reconstruct the printed Z13](shape-order.md). These tests concern sign arrangement. None identifies the underlying letters of plaintext.

## Layout and repetition

| Cipher | Rows | Distinct symbols | Most useful comparison |
| --- | --- | ---: | --- |
| Z408 | 24 × 17 | 54 | Homophonic substitution, several signs can represent one letter |
| Z340 | 20 × 17 | 63 | Homophonic substitution with an additional reading route |
| Z13 | 13 | 8 | Four signs recur, including one at positions 5, 7 and 9 |
| Z32 | 17 then 15 | 29 | Only C, O and 9 recur, each twice |

The two full grids and the first row of Z32 share a width of 17. This gives a layout hypothesis to test. The width alone cannot establish a common reading route. Both solved readings contain PARADICE and SLAVES, evidence of shared vocabulary independent of the symbol assignments.

## Pairwise comparison

Count distinct shared identifiers and distinct adjacent pairs after joining rows in printed order. Skip no symbols and do not wrap the end to the beginning. No two messages share an exact run of three consecutive identifiers in this order. Transposition can hide such matches.

| Pair | Shared symbols | Shared adjacent pairs |
| --- | ---: | ---: |
| Z408 and Z340 | 47 | 20 |
| Z408 and Z13 | 6 | 1 |
| Z408 and Z32 | 25 | 1 |
| Z340 and Z13 | 6 | 0 |
| Z340 and Z32 | 27 | 4 |
| Z13 and Z32 | 5 | 1 |

All four share `A E M z`. Z13 and Z32 also share `[`, absent from both longer texts in the [chosen encoding](../data/sources.md). Their only common pair is `AM`, at positions 12–13 and 9–10 respectively. All positions here start at 1.

The [symbol table](symbols.tsv) lists counts and key assignments. A dot in either letter column means no assignment. The literal dot in the symbol column is itself a ciphertext identifier.

## Does five matching assignments suggest key reuse?

Restrict both keys to the 47 shared signs. Hold Z408 fixed and randomly permute the Z340 letters among those signs, preserving the number of signs per letter. The mean is 124/47 or 2.64 matches. The exact probability of five or more is **12.05%**. This baseline allows accidental agreements and assumes signs are exchangeable. It cannot exclude selective reuse.

To reproduce the exact calculation, count each letter's multiplicities a and b in the restricted keys. For each letter form a polynomial whose coefficient of degree j is C(a,j) C(b,j) j! for j from zero through min(a,b). Multiply the polynomials and call the coefficients rⱼ. These count ways to fix j matching assignments between distinct slots. Inclusion-exclusion gives the probability of exactly k matches as the sum over j ≥ k of (−1)^(j−k) C(j,k) rⱼ (47−j)! / 47!. Sum for k ≥ 5.

## A constraint for Z13

Direct substitution in printed order gives the following partial readings. Underscores mark missing assignments.

```text
Z13    AENz0K0M0[NAM
Z408   WEED_S_H__EWH
Z340   DREA_A_O__EDO
```

Both keys leave four positions open but only two distinct signs unknown. Under a fixed symbol-to-letter substitution, positions 5, 7 and 9 must agree. That leaves at most 26² = 676 completions per inherited key. For example, extending the Z340 prefix into DREAM A TORPEDO would require M, T and R for the very same sign. [Prior work](https://github.com/winchxyz/zodiac-z13-z32/blob/main/REPORT.md) discusses this ambiguity. Splitting the sign into three would need independent evidence. Neither partial reading establishes a name or an identity.

The [interval counts](intervals.md) test repetition spacing against both solved orders. The [five-position analysis](shared-positions.md) measures what the location of the shared signs forces and how the result changes with the choice of thresholds.
