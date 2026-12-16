# Does a single surviving word sequence identify the Z340 rule?

The [transfer search](transfer.md) leaves one spelling under a shared strict rotation hypothesis. The [control plan](transfer-controls-plan.md) followed discovery. Its purpose is to estimate how easily those same criteria select a single answer elsewhere.

## Move the shared signs

Keep fixed the three pairs in Y and every route, spelling and placement of the signs in X. Place the five shared labels without replacement in Y's 26 singleton slots. This leaves the Y-only test unchanged. The [C++ enumeration](../src/attestation/transfer.cpp) first checks all 6,974 cases against the Python results. It represents the 126 cases that survive Y as bits and tests the five shared signs together with X. A passing partial assignment can always be completed by using separate unused letters on the three X-only signs.

| Conditions on X, given strict projected Y | No reading | One (route, reading) | One distinct reading | Largest number of readings |
| --- | ---: | ---: | ---: | ---: |
| Printed X | 2,291,103 | 835,081 | 1,247,352 | 20 |
| Projected X | 2,533,850 | 866,691 | 1,297,509 | 18 |
| Both X orders | 2,583,246 | 871,254 | 1,302,590 | 18 |
| Both, also requiring original printed X and Y | 2,929,466 | 925,900 | 1,365,014 | 17 |

The denominator is 7,893,600 in each row. For both X orders, uniqueness of the reading occurs about 16.5% of the time. The specific SEVENCY reading survives at least once under 569,124 layouts, about 7.2%. The two statistics answer different questions and must not be multiplied. This spelling was selected using the real layout. [Histograms](results/runs/transfer/positions.tsv) · [Per-string counts](results/runs/transfer/carriers.tsv)

The counts change with the comparison group. Permuting only the five actual slots yields one reading in 70 of 120 cases. Moving A, E and M across capital-letter singletons gives 508 of 2,730 with one reading. The SEVENCY reading survives in 36 and 168 layouts respectively. Of seven layouts preserving the two local spacings as well, the original is the only one with a unique reading. The small set already conditions on striking features of the observation.

## Vary which words were reversed

Keep the nine word lengths and choose six of the words to reverse. Run the transfer and the one-edit test for every set, including the original. Each set has its own projected X. The 84 sets give 3,122 distinct orders when summed within sets and 3,893,828 (order, reading) cases under substitution. There is substantial overlap between sets.

| Criterion | Zero readings | Exactly one | More than one |
| --- | ---: | ---: | ---: |
| Strict projected Y and printed X | 10 | 8 | 66 |
| Strict projected Y and projected X | 11 | 11 | 62 |
| Strict projected Y with both X orders | 11 | 11 | 62 |
| Also require original printed X and Y | 15 | 12 | 57 |

The 11 unique results for both X orders include six distinct spellings. Three templates isolate the same RADRIAN ending. Only one template, `011011101`, gives any exact phrase under the joint test. Its flags are a one-step cyclic shift of the historical `101101110`. That relationship was noticed afterwards. Its exact results are ONE HALF RADIAN PLUS followed by TWENTY TWO, EIGHTY TWO or NINETY TWO INCHES. The same template permits 2,856 distinct readings with one edit allowed. [Results by template](results/runs/transfer/templates.tsv) · [Individual survivors](results/runs/transfer/survivors.tsv)

## How well does X read?

Before requiring rotations for the three free values, assign all 17,576 triples. The [held-out language tests](visible.md) score each pattern by the sum of the probabilities of its completions. Count the permutations of the five visible letters with a score at least as high as the observed one. This explicitly counts ties.

| X pattern | Brown | With early letters | With solved texts |
| --- | ---: | ---: | ---: |
| UD?I???O?Y?UO | 12/120 | 20/120 | 24/120 |
| I?DU???OY?U?O | 16/120 | 32/120 | 28/120 |

[All patterns and controls](results/runs/transfer/language/ranks.tsv) · [Completions with rotations](results/runs/transfer/fills/compatible.tsv) · [Selected word breaks](results/runs/transfer/fills/parses.tsv)

Among the 2,200 strict completions of each X pattern, the pooled vocabulary gives zero literal parses in either order. The printed pattern allows no one-edit parse. The projected pattern allows 58, only one under the short-token limit. That one needs IM DULY LOY LUMP for the actual letters IMDULYLOYLUMO. The exact control phrases also produce fragmentary word breaks such as RIDE BE BD BAD RD. The [annotated changes in the solved messages](../data/solutions/edits.tsv) include no T becoming C. This small, selected sample cannot rule out that error. In particular, the spelling convention in PARADICE is an S becoming C.

## Reproduce

Run these after the [transfer calculation](transfer.md), with the release C++ targets built and the same language inputs as [the visible-letter check](visible.md).

```sh
p=research/results/runs/transfer
python3 -B src/runs/templates.py data "$p" 5
build/attestation_transfer "$p/physical.tsv" "$p"
build/attestation_visible build/inputs build/outputs/spacing/terms.tsv "$p/patterns.tsv" research/results/runs/attestation/passages.tsv "$p/language"
build/attestation_fills build/inputs build/outputs/spacing/terms.tsv "$p/survivors.tsv" "$p/fills"
build/attestation_visible build/inputs build/outputs/spacing/terms.tsv "$p/fills/patterns.tsv" research/results/runs/attestation/passages.tsv "$p/fills"
```
