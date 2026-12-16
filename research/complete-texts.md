# What the full Z13 order rules out

**Every [complete one-edit spelling of Z32](whole-terms.md) forces a break in the cycle for the letter behind M or the letter behind O.** This holds across all assignments to the three private Z13 signs. There is no assumption that different signs represent different letters. The [experiment](complete-texts-plan.md) concerns two complete number and unit terms with AND or PLUS. It does not determine the wording intended by the author.

## A check using only two signs

X is `AENz0K0M0[NAM`. Y is `C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9`. These are [sign labels](../data/sources.md). Plaintext positions start at one.

Take any two signs giving the same letter. If that letter uses a fixed cyclic order, erasing all other signs leaves an alternating sequence on those two, with either starting point in each message. A sign occurring twice in one text therefore forces the other sign to appear between those occurrences, even if it was noticed in the other text.

* M appears at X8 and X13. Between them are `0[NA`. Of those four, only the hook and A occur in Y. The M letter at Y10 may recur in Y only at 8 and 9.
* O appears at Y6 and Y14. Its letter cannot occur in Y1–5 or Y15–32. All signs in the gap occur only once in Y.

| Visible contradiction | Distinct Y readings |
|---|---:|
| M alone | 16 |
| O alone | 22 |
| Both | 80 |
| Neither | 0 |

A failed check on both signs can involve only one plaintext letter if they are equal. Passing either check alone does not guarantee a cycle for that letter. The [Lean proof](../src/Zodiac/Connected/Obstruction.lean) counts these visible contradictions and excludes a perfect shared rotation even with arbitrary letter-specific periods and separate starts. The [two witnesses](../src/Zodiac/Connected/Sharp.lean) verify that each sign can be the only failure, with distinct letters on X. The [placement comparison](whole-positions.md) gives a baseline.

## Exactly which letters must fail?

Retain a single deterministic sign-to-letter key and allow a set of plaintext letters to ignore their cycle. For each of the 118 Y readings there is a unique smallest such set by inclusion. A larger set works precisely when it contains that set. The claim concerns the minimum set over possible X completions. Individual assignments can bring additional failures.

Read the [46 groups](../src/Zodiac/Exempt/Statements.lean) as follows. If the signs in a group all represent one letter in Y, flag that letter. Count each letter only once.

* In each of 44 pairs, erasing all other signs puts one sign next to itself and leaves the other sign present somewhere.
* Two triples require order as well. The signs `k[E` leave `E[` in X and `k[E` in Y. The predecessor of the hook would be E in X and k in Y. The signs `J[z` leave `z[` in X and `J[z` in Y. Again the predecessors disagree. Six Y strings have a conflict of this sort that the pairs alone miss.

These groups are sufficient for the 118 and need not suffice for other families. The [necessary conditions](../src/Zodiac/Exempt/Rules.lean) establish actual conflicts. The [verified cycles](../src/Zodiac/Exempt/Rows.lean) give an explicit order for every unflagged letter. The [classification](../src/Zodiac/Exempt/Sufficient.lean) proves both directions. It makes no distributional assumption about the language.

Three private X signs can optionally take values from the last row of Y. The earlier link from A to C has already been excluded by [disagreement at Y9 and Y26](whole-terms.md).

| Link | Added requirement | What to add to the flagged set | Increases its size |
|---|---|---|---:|
| L | N takes Y28 | The Y28 letter | 70 of 118 |
| P | 0 takes Y30 | The Y30 letter | 106 of 118 |
| W | K takes Y31 | Nothing | 0 of 118 |

N occurs twice and 0 three times in X. L and P never occur there. Linking either pair violates the alternating sequence condition. The Y28 and Y30 letters always differ in this list, so the two increases are additive. K occurs only once. W's lack of effect is specifically verified for this list. Even if W rules out some individual assignments, a minimum still exists with W required.

| Additional links, with or without W | One failing letter | Two | Three | Four | Five |
|---|---:|---:|---:|---:|---:|
| Neither | 23 | 56 | 35 | 4 | 0 |
| L | 4 | 38 | 58 | 18 | 0 |
| P | 0 | 23 | 67 | 25 | 3 |
| L and P | 0 | 4 | 39 | 68 | 7 |

The [counts and lower bound](../src/Zodiac/Exempt/Counts.lean) are kernel-checked. If X must have eight distinct letters, [test that condition on the constructed key](../src/Zodiac/Exempt/Distinct.lean). A failure there rules out the reading with those links. Otherwise the same minimum still works.

## What spelling tolerance leaves

All 118 Y readings force seven positions of X, yielding 26 different patterns. Each pattern has 26³ completions. This gives 456,976 distinct X strings and 2,073,968 (X,Y) pairs. Of those pairs 78,552 have exactly one failing letter. Requiring a distinct letter for each X sign leaves 566,580 pairs overall, 41,680 with just one failing letter.

Use the [earlier vocabulary rules](attestation.md), including the cap of one token of length at most two in rows marked limited. A plus sign separates the number of literal matches from additional matches with one edit. The extra edit is in X, independent of the edit in Y.

| Vocabulary | Distinct X | All pairs | Pairs with distinct X letters per sign | Pairs with just one failed letter |
|---|---:|---:|---:|---:|
| Early | 0 + 141 | 0 + 569 | 0 + 0 | 0 + 0 |
| Early, limited | 0 + 2 | 0 + 4 | 0 + 0 | 0 + 0 |
| English | 11,899 + 65,605 | 46,486 + 283,793 | 1,599 + 36,764 | 208 + 2,547 |
| English, limited | 91 + 5,630 | 372 + 21,765 | 1 + 2,433 | 1 + 50 |
| Union | 12,338 + 66,956 | 47,250 + 286,599 | 1,750 + 37,398 | 210 + 2,554 |
| Union, limited | 92 + 5,644 | 373 + 21,821 | 1 + 2,464 | 1 + 50 |

The two early limited strings are `NEWININENIWNE` and `NEWINONENIWNE`. Removing W at X11 gives NEW I NINE NINE or NEW IN ONE NINE. Each occurs with two spellings of the same Y phrase. In all four pairs X happens to satisfy P and the letters E, I and N all break rotation. Neither string forms a convincing answer to the name prompt. The separate [known-plaintext experiment](attestation.md) shows that short words, boundaries and vocabulary coverage can also hide real passages.

The [pattern totals](results/runs/connected/patterns.tsv) count X once. The [pair totals](results/runs/connected/pairs.tsv) record **all** links actually satisfied by each assignment. To require a link, include every row containing it. [Selected strings](results/runs/connected/selected.tsv) include every early limited success and literal limited union match. An edit code of 2 means no permitted path was found. A sequence of words in this output is a segmentation, with no attribution to an individual.

```sh
cmake --build build --target attestation_connected test_attested_connected
ctest --test-dir build -R attestation_connected --output-on-failure
OMP_NUM_THREADS=5 build/attestation_connected build/inputs build/outputs/spacing/terms.tsv research/results/runs/whole/edits.tsv research/results/runs/connected
lake build Zodiac.Connected.Sharp Zodiac.Exempt.Counts
```

The [vocabulary preparation](attestation.md) supplies the first two inputs. The [C++ implementation](../src/attestation/connected.hpp) caches all eight subsets of private signs per letter, so a change to the three assignments touches at most three entries. The [direct tests](../tests/attestation/connected.cpp) reconstruct all letter groups, including collisions among private signs.
