# Let the number of signs per letter vary

The [historical-period test](period-controls.md) rejected every known plaintext window with the same repeat counts as Z32. If each letter can use any number of signs, two comparisons describe exactly when Z32 fails. The [test plan](floating-plan.md) concerned lengths and order alone. A reading passing the test still needs independent language evidence.

## Two checks for Z32

Let Y be the 32 letters. The sign labels C, 9 and O are [transcription symbols](../data/sources.md). They need not stand for those plaintext characters. All positions below start at one. A sign always gives the same letter. Each plaintext letter uses its own cycle of distinct signs, with a free starting place.

* C occurs at 1 and 26. Its letter fails if it also appears at 27–31.
* O occurs at 6 and 14. Its letter fails if it also appears at 1–5 or 15–32.

The set of failed letters is exactly the union of these two results. In particular, the sign at 2 and 32, called 9, never causes a further failure by itself. Its interval covers every sign except the first occurrence of C. The second C already lies inside it. If the letters behind C and 9 agree, their two appearances in succession at the end must have nothing of that letter between them. This is already covered by the C check.

For example, for a letter with a repeated sign, one trip from the first appearance of that sign up to the second must visit each sign for that letter exactly once. This explains why the C check ignores position 32. Its sign has already occurred inside the interval. The [Lean criterion](../src/Zodiac/Floating/Logic.lean) proves necessity and sufficiency, including coincident letters behind the repeated signs.

With X, initially use **only the first occurrence of each X sign**, require eight different letters for those eight signs and allow a fresh starting place for each text. For each of the three doubletons, its letter also fails if it is assigned to any of N, 0 or K, the three signs absent from Y. Those private signs cannot occur inside the required interval. This is a different test from [reading every occurrence of X](complete-texts.md).

| Conditions | No failures | One letter | Two letters | Three letters |
|---|---:|---:|---:|---:|
| Y alone | 35.781% | 55.198% | 9.020% | 0 |
| X and Y, common signs | 23.878% | 54.234% | 20.455% | 1.433% |
| Also match X1–5 to Y26–30 | 34.696% | 57.098% | 7.994% | 0.213% |
| Also match X1–6 to Y26–31 | 37.587% | 56.444% | 5.969% | 0 |

Each row gives equal weight to [distinct assignments](results/runs/floating/baseline.tsv) obeying its equality and distinctness constraints. Ordering the cycles differently does not add weight. The [sharp examples](../src/Zodiac/Floating/Tight.lean) and [five versus six links](../src/Zodiac/Floating/Optimal.lean) prove that all the displayed maxima can occur. Six links force the C letter to differ from all five tail letters and the three private X letters.

Among all 26²⁹ assignments on Y, exactly `26^8 × 25^16 × 24^5` pass. Choose O and the seven signs inside its interval freely. Of the 21 remaining signs outside that interval, 16 must avoid the O letter, including C. Five must avoid both O and C. For two different failures choose different C and O letters. Inclusion and exclusion on the remaining 20 outside signs gives

```text
26^8 × 25 × (26^20 − 25^5 × 26^15 − 25^20 + 24^5 × 25^15).
```

The [counter](../src/runs/floating.py) groups the remaining letters by which forbidden positions they already occupy. It counts assignments respecting each subset of the repeated-letter constraints, then recovers counts by exact number of failures. The [tests](../tests/runs/test_floating.py) compare partial assignments with direct completion and rotation checks.

## Complete terms at any position

Keep both orders of the [number and unit menu](grammar-plan.md), with AND or PLUS. Count each placement once under the minimum number of failed letters among all its completed messages. A different completion of the same placement need not have that minimum.

| Conditions | Connector | All | Zero | One | Two |
|---|---|---:|---:|---:|---:|
| Y | AND | 5,293 | 1,112 | 3,459 | 722 |
| Y | PLUS | 2,942 | 1,035 | 1,631 | 276 |
| Shared | AND | 3,311 | 633 | 2,144 | 534 |
| Shared | PLUS | 1,766 | 570 | 987 | 209 |
| Five | AND | 475 | 114 | 345 | 16 |
| Five | PLUS | 205 | 61 | 139 | 5 |
| Six | AND | 398 | 104 | 294 | 0 |
| Six | PLUS | 168 | 59 | 109 | 0 |

All 566 six-link placements can be completed with at most one failure. No exact term pair fills [all 32 positions](whole-terms.md), even with rotations switched off.

## Known letters

Apply the test on Y alone to each [literal solved window](results/runs/floating/controls.tsv). Matching means 29 sign types with three doubletons. Reading and printed order reuse Z340 and should be analyzed separately. Overlapping windows are dependent.

| Source | Matching windows | Zero failures | At most one | Zero across all windows |
|---|---:|---:|---:|---:|
| Z408 | 29 | 22 | 29 | 204 of 359 |
| Z340 reading | 8 | 1 | 6 | 6 of 309 |
| Z340 printed | 23 | 12 | 16 | 69 of 309 |

The large loss for the known Z340 reading is reason to report counts at multiple tolerances. Recreate the [placement counts](results/runs/floating/connected.tsv) and the other two tables with `python3 -B src/runs/floating.py data research/results/runs/floating`.
