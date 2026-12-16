# What happens beyond the first five letters?

Adding Z32 increases the weight of the opening **OFTHE** in all 30 [joint fits](results/emission/retention.tsv). There is much less agreement on how the reading ends. The most successful completion by number of wins, `OFTHESEMENTOM`, is the leader in 12 of the 30 fits. It wins none of the ten fits using three-letter spans. Even its largest individual share is only 5.93%, with an estimated numerical standard error of 0.45 percentage points. No choice of spaces enters this test.

## Openings

The [design](leaders-plan.md) follows the [prediction of F and H](extension.md). It uses one sign per letter in X, the printed Z13, and several possible signs per letter in Y, the printed Z32. Each language setting is paired with the same five inventory and noise choices as in the earlier study. The two [after IS](boundary.md) fits alter how X starts. Each row has the same ciphertext. A range describes five different models.

| Language | First in X alone | Share in X | OFTHE in X | OFTHE with Y | INTHE with Y |
| --- | --- | ---: | ---: | ---: | ---: |
| Brown 3 | OFTHEVEREDTOR | 0.40% | 8.04% | 11.72–24.89% | 1.46–2.06% |
| Books 3 | OFTHEVEREDTOR | 0.42% | 7.96% | 11.17–23.36% | 1.25–1.67% |
| Brown 5 | OFTHESEMENTOM | 1.24% | 10.22% | 19.09–39.82% | 4.47–5.84% |
| Books 5 | SMUCHTHEHOUSE | 1.24% | 11.51% | 18.54–36.06% | 3.94–5.21% |
| Brown 5 after IS | INTHESELECTIL | 1.95% | 9.86% | 16.48–31.09% | 12.36–17.42% |
| Books 5 after IS | INTHEDESERTIS | 2.42% | 11.53% | 15.84–29.86% | 14.36–17.61% |

The openings were selected after seeing preliminary results. All five cells are counted together. Joining the most popular individual letters gives no guarantee of a frequent reading. In particular, OFTHE leaves 7,980 possible texts, including strings without any obvious sense.

## Complete readings

| Language | Winners among the selected texts, with number of settings | Both halves pick the full-sample winner | Share of all weight held by the original 32,768 with Y |
| --- | --- | ---: | ---: |
| Brown 3 | OFTHEVERESTOR (3), OFTHEVEREDTOR (2) | 3/5 | 44.91–57.88% |
| Books 3 | OFTHEVEREDTOR (4), OFTHEREMESTOM (1) | 4/5 | 45.25–55.86% |
| Brown 5 | OFTHESEMENTOM (5) | 5/5 | 78.35–87.97% |
| Books 5 | OFTHESEMENTOM (4), OFTHESEWERTOW (1) | 2/5 | 74.34–82.73% |
| Brown 5 after IS | OFTHESEMENTOM (3), INTHERECEPTIC (2) | 2/5 | 87.73–92.77% |
| Books 5 after IS | INTHEDESERTIS (3), INTHEDECEPTIC (2) | 4/5 | 86.45–91.05% |

The [ranked results](results/emission/ranked.tsv) give the short rank and two half-sample joint ranks. A tempting example selected by eye, `OFTHEDERECTOR`, differs by one letter from “of the director.” Its joint rank ranges from 67 to 2,576. The model scores the written letters. It supplies neither an interpretation nor an automatic correction to a more familiar word. A [separate sensitivity test](influence-plan.md) measures the effect of individual training letters.

## Coverage

The [short search](../src/emission/leaders.hpp) enumerates 165,765,600 assignments of six letters. Given those choices, E and the hook have 20 available letters each. In these models no factor spans both signs, so for each choice of E one can sum over the hook by subtracting the one forbidden letter. The same factorization bounds the maximum of each row. A row is pruned from the ranking only when its bound falls below the threshold. The [Lean argument](../src/Zodiac/Marginal/Pruning.lean) covers the arithmetic identities with exact values. The C++ implementation uses floating point. Its full sums agree with the earlier short-pattern sums to within 1.1 × 10⁻¹¹ in relative terms.

The [joint experiment](../src/emission/selected.cpp) uses the top 32,768 complete X readings plus every completion of each of OFTHE, INTHE and ONTHE. It also admits any other opening in the top three for that fit. The resulting sets contain 54,172 to 55,150 readings after removing duplicates. All probabilities in the tables use the [unrestricted joint estimates](results/emission/unrestricted.tsv) in the denominator. The selected sets account for an estimated 45.30–93.08% of that total. No upper bound rules out a better joint reading outside these sets.

## Reproduction

Use the same training files as the [extension calculation](extension.md) and its unrestricted results. Each joint estimate has 96 groups of 32,768 particles.

```sh
d=research/results/emission
mkdir -p build/leaders build/selected
for config in "brown 3 reset 9549322" "books 3 reset 403919" "brown 5 reset 556372" "books 5 reset 564424" "brown 5 after 505384" "books 5 after 735637"
do
  set -- $config
  name="$1$2-$3"
  list="build/leaders/$name.tsv"
  prefix="$d/openings-$name.tsv"
  build/emission_leaders "$1" "$2" "$3" 32768 "$prefix" >"$list"
  build/emission_selected "$1" "$2" "$3" 32768 96 "$4" "$list" "$prefix" "build/selected/$name.tsv" >"$d/selected-$name.tsv"
done
python3 -B src/emission/leaders.py build "$d"
```
