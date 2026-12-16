# Which letters does the long pattern predict for the short one?

**F and H at Z13 positions 2 and 4 lead in 28 of 30 settings.** These two letters would occupy positions 27 and 29 of Z32 under the same key. Their prior probability in the short pattern alone is already 9.55–13.04%, with rank one or two. Adding the long pattern raises their combined share to 14.08–40.22%, an increase by a factor of 1.40–3.63. The two exceptions favor N and H. All settings share substantial training data and assumptions. They are sensitivity checks on one observation.

The [test](extension-plan.md) uses printed order and the [one-sign rule](sparse.md) in X (Z13). It allows several signs for a letter in Y (Z32). A proposed answer, word boundary or suspect name is unnecessary. Each reading is scored as a string of letters. The change in weight from adding Y is the object of interest.

## The 62,990,928,000 readings

Write a, e, n, z, o, k, m, h for the values of the eight signs in order of first appearance in [X](../data/raw/z13.txt). Then

```text
position    1  2  3  4  5  6  7  8  9 10 11 12 13
sign        A  E  N  z  0  K  0  M  0  [  N  A  M
letter      a  e  n  z  o  k  o  m  o  h  n  a  m
```

[Y](../data/raw/z32.txt) has the shared signs at 8, 9, 10, 27 and 29, in the order h, a, m, e, z. All five must have different values in this model. The [Lean count](../src/Zodiac/Marginal/Bundles.lean) gives 7,893,600 five-letter assignments and 7,980 complete X readings per assignment. Their product is 62,990,928,000. None is dropped for spelling or rarity.

For each of the 7,893,600 assignments compute F, the total language weight over the remaining n, o and k. For fixed o the text breaks into four factors.

| Positions | Dependence on n and k |
|---|---|
| 1–5 | n |
| 6–7 | n and k |
| 8–10 | k |
| 11–13 | n |

Use the middle two-variable factor as a matrix with rows n and columns k. Zero entries that reuse a letter. Multiply by the third factor on the right and the product of the first and last on the left, then sum over o. The [formal statements](../src/Zodiac/Marginal/Tensor.lean) and [proofs](../src/Zodiac/Marginal/Product.lean) cover this identity for languages using up to four previous letters and nonnegative integer weights. Common denominators can be cleared for rational weights. The [C++ version](../src/emission/tensor.hpp) works in double precision with vectorized dot products. Its sum over all shared assignments agrees with the independent [short marginal](short.md) calculation at q = 1 within 2.42 × 10⁻¹² relative error. [A nine-letter test](../tests/emission/tensor.cpp) covers 362,880 assignments, comparing both ordinary and reweighted sums to direct evaluation.

## Conditioning on Y

If a letter has m available slots and r of them are in use in Y, the probability that X chooses an unused one is (m−r)/m. Matching one specific slot in Y has probability 1/m. Given a completed Y assignment, use one 1/m for each of the five shared signs. For n, o and k multiply the corresponding terms in the sum by their respective unused fractions. Call this new sum G. The same proof gives 0 ≤ G ≤ F after rescaling.

The [conditional sampler](../src/emission/coordinate.hpp) builds a tree from F divided by the five matching capacities. It uses the conditional probabilities along the tree for Y's five shared positions. The last correction is G/F. The correction accounts for all three signs that **must not** match any in Y. With total inventory M use the same factor (M)₈/(M−29)₃ as in the [joint design](emission.md), where (M)ₖ is the falling factorial. This yields a common-key to separate-labeling likelihood ratio. The [saved estimates](results/emission/unrestricted.tsv) include the positive matches alone and the complete event.

Each row below summarizes five inventory and noise settings. Numerical errors are the ranges of estimated standard errors for the full likelihood ratio. The last two columns refer to the joint fit.

| Language and context | Five positive matches | Full pattern | Numerical error | Most likely Y 8–10 | Most likely X 12–13 |
|---|---:|---:|---:|---|---|
| Brown 3 | 3.11–3.77 | 2.24–2.72 | .011–.018 | DON, DOR, SOR | OR |
| Books 3 | 3.17–3.65 | 2.31–2.63 | .011–.020 | DOR, DON | TH, OR |
| Brown 5 | 2.92–3.97 | 2.05–2.80 | .019–.050 | NOM | ON, OR, OM |
| Books 5 | 2.85–3.61 | 2.00–2.55 | .021–.049 | NOM, BUT | ON, OW, OR |
| Brown 5 after IS | 3.32–4.62 | 2.33–3.23 | .025–.057 | NOM, PIC | OM, IC, OR |
| Books 5 after IS | 3.31–4.26 | 2.34–3.01 | .033–.065 | RIS, PIC | OR, IC |

The [projection table](results/emission/projections.tsv) retains the ten leading choices before and after observing Y along with selected checks. For Brown 5 at reset with Z340 counts and noise 0.85, F and H go from 11.09% to 39.85% with numerical error 0.97 percentage points. The two halves give 38.78% and 40.86%. The two-letter ending OR leads in 20 of 30 runs. RAN at Y 8–10, prominent in the [restricted repairs](repair-class.md), receives 0.087–0.498% here. A pair or triple with the largest marginal probability may occur in many poor full readings.

For the 20 settings with a previous [direct estimate](results/emission/joint.tsv), the largest standardized discrepancy is 3.17 nominal standard errors. For Books 3, Z340 and noise .85, direct sampling gives 2.46 ± .05 and this method 2.63 ± .02. The earlier short-first and long-first estimates were 2.60 and 2.32. The disagreement puts a limit on how much precision to report. These estimates use different computational methods but the same assumptions about signs, language and key sharing.

## Reproduction

Use 96 independent groups, 32,768 particles per group and 4,096 stratified terminal samples. All X probability sums before Y are deterministic for a given language model. The [program](../src/emission/extension.cpp) writes raw group estimates to standard output and intermediate tables under the build directory. The summary program also uses the [repair class runs](repair-class.md).

```sh
d=research/results/emission
mkdir -p build/extensions
for config in "brown 3 reset 6542277" "books 3 reset 8124591" "brown 5 reset 615667" "books 5 reset 4729855" "brown 5 after 958414" "books 5 after 4320997"
do
  set -- $config
  name="$1$2-$3"
  build/emission_extension "$1" "$2" "$3" 32768 4096 96 "$4" "build/extensions/$name.tsv" >"$d/extension-$name.tsv"
done
python3 -B src/emission/ablation.py build "$d"
```
