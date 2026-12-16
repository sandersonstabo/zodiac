# Can language identify the five pinned signs?

[Design](visible-plan.md) · [All scores and winning strings](results/runs/visible/ranks.tsv) · [Row hypotheses](last-row.md)

The shared key projects 22 different patterns onto Z13, two from exact Z32 openings. Given each pattern there are three free signs, one singleton, a pair and a triple. Compare the order of the already fixed values with **every distinct permutation of those values**. For each such assignment sum probabilities over the full 26³ allowed fillings. The score tests whether the order is helpful to ordinary prose. It is conditional on the supplied letters and cannot identify a person.

| Z32 opening | Brown | Brown and early letters | With solved text |
| --- | ---: | ---: | ---: |
| HALF RADIAN AND AN IN | 28/60 | 30/60 | 28/60 |
| HALF A RADIAN ZERO IN | 107/120 | 104/120 | 98/120 |

Numerators count shuffled assignments at least as good as the observed one, including itself. Fewer assignments in the first row come from the repeated N. The strongest of all 22 under the primary mixture has 13/120, already more than 5% without correcting for selection. It comes from a changed reading. For the 22-way search a Bonferroni adjustment gives 1. The comparisons are sensitivity tests under uniform assignments within a fixed multiset. A historical author need not assign them uniformly.

## Tests on genuine messages

There are 15 literal windows giving the same three hidden multiplicities and 136 ways of hiding signs. Here the known key supplies all other values. In the shuffle comparison vary the first five visible distinct signs in order of appearance, fixing any remaining ones. For exact letter recovery keep all the pins correct. Ties use the least favorable rank. The table gives counts with rank at most each cutoff. Rejection misses all cutoffs. The final column counts original windows whose median rank across their hidden triples is at most 10.

| Score | Allowed out of 136 | First | Top 10 | Top 100 | Windows out of 15 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Early vocabulary | 48 | 34 | 38 | 46 | 4 |
| Early, limited | 40 | 32 | 38 | 40 | 4 |
| Pooled vocabulary | 120 | 44 | 57 | 81 | 6 |
| Pooled, limited | 92 | 37 | 69 | 92 | 7 |
| Brown | 136 | 86 | 115 | 129 | 13 |
| Brown and early letters | 136 | 71 | 107 | 121 | 13 |
| With solved text | 136 | 71 | 107 | 122 | 13 |

The true pins reach the best 5% by total probability in 119 of 136 tests for the primary model, with a median that good for 13 of the 15 windows. The two exceptions start at Z340 reading positions 144 and 145, crossing the garbled PARADLCE and SOOHER text. Median completion ranks there are 155 and 213.5. All 15 windows fall in just five overlapping groups, two windows from Z408 and 13 from Z340. They have nine or ten distinct signs instead of eight. Only Z340 position 225, WHEN THEY REACH, has two known word boundaries. That window has median rank one under the primary model. It cannot support a separate estimate for whole phrases. Both exact proposals are weak under a prose model, with substantially less reason to expect a high score if Z13 contains a name or several errors.

## Computation

* [Existing smoothed models](../src/language.hpp) use up to four preceding letters, 400 of 500 Brown documents, then 25% from seven earlier texts, then 10% from the other solved cipher. For Z13 both solved ciphers can enter the last model. Only the first 390 Z408 letters are used. The primary model uses no solved plaintext for training. The products are probabilities of literal strings including mistakes. No word splitting is required.
* Vocabulary ranks use the [same parser](../src/attestation/cover.hpp) across the early and pooled vocabulary. A literal split outranks one edit. Break ties on cost. Limited allows at most one token of length at most two. A rejected truth has no rank. The exact and additional one-edit counts agreed with the independently generated Z13 lists for every pattern and vocabulary.
* In the TSV, `wholeOrExact` is a boundary flag on solved windows and a count of exact source histories on Z13. `first` and `last` bracket all ties for the true answer. For dictionary scores `bestLog` stores negative cost. For character scores it is log probability. `logMass` is the log of the sum over completions. The latter three rows per case admit all fillings and have no edits. Only a representative winner is printed for ties.
* [Lean](../src/Zodiac/Visible/Exhaustion.lean) proves cardinality, uniqueness and coverage for arbitrary three signs present in a word, then verifies the concrete Z13 case. [Calibration](../src/Zodiac/Visible/Calibration.lean) proves at most n entries in a finite list can have inclusive descending rank at most n. It gives the multiple-score bound for a common reference list. Natural-number scores suffice to encode any finite ordering including ties. The floating-point computation and historical model assumptions are outside these proofs.

```
OMP_NUM_THREADS=5 build/attestation_visible build/inputs build/outputs/spacing/terms.tsv research/results/runs/row/scores.tsv research/results/runs/attestation/passages.tsv research/results/runs/visible
```
