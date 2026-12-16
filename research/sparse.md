# Can one key allow very different numbers of repeated signs?

**Yes, in a precise family of models.** Reserving a single sign per letter for Z13 and using all available signs in Z32 fits the short pattern much better than using the full sets in both. Most of this advantage comes from how many signs repeat. The specific arrangement of the repeats supplies much less information.

The [design](sparse-plan.md) starts from two earlier observations about Z13. [Section 4.5 of a separate analysis](https://github.com/winchxyz/zodiac-z13-z32/blob/main/REPORT.md) considers simple substitution versus a homophonic inventory. [The Zodiac Archive](https://thezodiacarchive.com/findings) compares the short messages' repeat counts. The question here is whether the two messages could draw on the same sign inventory under different selection rules.

## Two uses of one inventory

For each letter independently, X (Z13) uses a single sign with probability q. Choose that sign uniformly from its slots and use it again each time the letter recurs in X. Otherwise use the [full cyclic rule](emission.md). Y (Z32) always uses the full rule with a fresh starting point. A common sign still represents one particular slot and one plaintext letter.

At q = 1 the eight signs in X must have eight different plaintext letters. A letter of X can have several different signs in Y. At q = 0 both messages use the full rule. This is a hypothesis about how the short message was prepared. A small number of repeats in the long message does not establish this process.

The [exact pattern sums](results/emission/effects.tsv) use all 26⁸ letter assignments, with zero weight for incompatible choices. The table gives the ratio of X pattern probabilities at q = 1 and q = 0. Each value uses the reset language model. The column labels give the source of slot counts and the noise probability.

| Training and span | Z408, .33 | Z408, 1 | Z340, .85 | Z340, 1 | Z340, .66 |
|---|---:|---:|---:|---:|---:|
| Brown 3 | 2,768 | 142 | 325 | 211 | 621 |
| Books 3 | 2,592 | 135 | 294 | 192 | 552 |
| Brown 5 | 2,984 | 145 | 352 | 220 | 720 |
| Books 5 | 2,720 | 140 | 314 | 199 | 630 |

Adding both [after IS](boundary.md) variants makes 30 combinations. All 30 increase across the seven tested q values. The [multiplicity control](shape.md) changes the scale of the result. Once we give both rules the information that the pattern contains one triple, three pairs and four singles, the advantage drops to **1.38–2.30**. Most of the signal can therefore be explained by the repeat counts. A search that already conditioned on those counts must not claim the larger factor a second time.

## Averaging over the restriction probability

For a fixed candidate, a letter appearing only once in X chooses one uniform slot under either rule. Even if a sign is shared with Y this equivalence holds. At most six letters in 13 cells can occur at least twice. For d such letters, choosing some particular k of them to be restricted contributes qᵏ(1−q)ᵈ⁻ᵏ to the mixture. Its integral from zero to one is k!(d−k)!/(d+1)!.

The [seven weights](averaging-plan.md) reproduce all these moments. [Lean checks](../src/Zodiac/Marginal/Quadrature.lean) the bound on d and the exact integer identities after clearing denominators. Average the raw masses of the observations and subevents before dividing. Under a uniform q, X is 36.7–841.2 times as likely as at q = 0 in these models. Under equal prior weight on q = 0 and q = 1 the posterior will naturally favor the latter. Neither prior is a historical fact.

For the filter, after t identical signs for a letter with m > 1 slots, the full rule has relative weight (1−q)(e/m)ᵗ⁻¹ versus q for the one-sign rule. The first sighting cancels. A second distinct sign forces the full rule. The likelihood of self-transitions on the full wheel is independent of its ordering. The [posterior argument](../src/Zodiac/Emission/Posterior.lean) allows [the implementation](../src/emission/restriction.hpp) to share the state tracking the order. With one slot, both rules coincide.

## Does a shared key still help?

The [joint table](results/emission/joint.tsv) compares one key to independent labelings of Z13 and Z32. It includes all three absent signs. The five columns in the previous table are summarized here as ranges. Each uses both message orders with the exact X normalizer. The independent combination column comes from a second experiment that fitted the two messages separately before matching the signs.

| Training | q = 0 | Uniform q | q = 1 | q = 1, independent fits |
|---|---:|---:|---:|---:|
| Brown 3 | 2.05–2.21 | 2.20–2.59 | 2.26–2.60 | 2.25–2.85 |
| Books 3 | 1.87–2.11 | 2.31–2.58 | 2.28–2.67 | 2.36–2.84 |
| Brown 5 | 1.86–2.21 | — | 2.05–2.67 | — |
| Books 5 | 1.84–2.04 | — | 2.01–2.66 | — |

The five-letter runs tested only the endpoints and their equal mixture on the joint pattern. The uniform q experiment with all seven settings was performed for X alone at both spans, and for the joint pattern only at span three.

A few results show larger numerical discrepancies than the reported errors suggest. The two processing orders differ by 4.72 estimated standard errors for books 3 with Z340, noise one and q = 1/2. At q = 1 the largest disagreement is 4.27 with Brown 5, Z340 and noise one. The [full extension calculation](extension.md) integrates X out first at that endpoint and offers a useful cross-check. The modest likelihood ratios are conditional on the particular inventory, language and independent-label alternatives.

## Consequences for letter guesses

In X alone the most likely letters for the two final signs are OR in five language settings, ON in Brown 5 at reset. Their probabilities range from 5.8% to 10.1%. Requiring both [proposed trigrams](anchors.md) is impossible at q = 1 because two different signs would stand for N. With uniform q their joint conditional probability ranges from 0.077 to 2.30 per million. The [repair experiment](repair-class.md) tests the complete set at distance one from the two proposed blocks under the one-sign rule.

## Reproduction

The [C++ marginal calculation](../src/emission/sparse.cpp) writes the exact sums up to floating-point rounding. Use the existing model inputs and write the raw files into the results directory. Seeds below are decimal integers.

```sh
d=research/results/emission
for model in brown books
do
  for span in 3 5
  do
    build/emission_sparse "$model" "$span" reset >"$d/sparse-$model$span-reset.tsv"
  done
  build/emission_sparse "$model" 5 after >"$d/sparse-${model}5-after.tsv"
done
build/emission_joint brown 3 merge 8 16384 12 64 36451992 >"$d/joint-merge-brown3.tsv"
build/emission_joint books 3 merge 8 16384 12 64 78723522 >"$d/joint-merge-books3.tsv"
build/emission_joint brown 3 direct all 32768 1 128 46483521 >"$d/joint-direct-brown3.tsv"
build/emission_joint books 3 direct all 32768 1 128 722538158 >"$d/joint-direct-books3.tsv"
build/emission_joint brown 5 direct ends 65536 1 160 954853 >"$d/joint-direct-brown5.tsv"
build/emission_joint books 5 direct ends 65536 1 160 857515 >"$d/joint-direct-books5.tsv"
python3 -B src/emission/priors.py "$d" effects
python3 -B src/emission/priors.py "$d" joint
```
