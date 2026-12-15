# How much did the cutoff cost?

**The search dropped many score winners. Recovering them did not recover a single complete 32-letter passage.** In the general model, the width-32 beam missed the optimum in 170 of 668 trials on solved 32-letter text. Only two of the 668 planted answers were even in the exact best 32. This distinguishes the quality of the search from the quality of the score.

This follows the [comparison plan](components-plan.md) and uses the corrected seven-transcript writer input. It covers the short-context score. A network with access to the entire string does not satisfy this decomposition. The masks reveal only which positions are known. The trials on solved text retain actual visible letters and do not inherit the unverified assumptions used to generate the target placements.

## Passage controls

The [paired records](results/components/controls.tsv) use one-based positions. Opposite means that an estimate from the other solved cipher contributes 10% to the writer transition table. The same windows occur under several models and adjacent windows overlap. The columns count passages. Each row compares the same masks and the same order of guessing the missing letters.

| Letters | Source | Score | Cases | Beam missed winner | True first, both methods | True in beam's 32 | True in exact 32 |
|---|---|---|---:|---:|---:|---:|---:|
| 13 | Solved | General | 706 | 32 | 1 | 10 | 16 |
| 13 | Solved | Writer | 706 | 59 | 1 | 19 | 22 |
| 13 | Solved | Opposite | 706 | 82 | 1 | 19 | 23 |
| 13 | Brown | General | 706 | 51 | 5 | 27 | 27 |
| 13 | Brown | Writer | 706 | 63 | 3 | 20 | 26 |
| 32 | Solved | General | 668 | 170 | 0 | 2 | 2 |
| 32 | Solved | Writer | 668 | 179 | 0 | 1 | 3 |
| 32 | Solved | Opposite | 668 | 181 | 0 | 1 | 2 |
| 32 | Brown | General | 668 | 179 | 0 | 2 | 4 |
| 32 | Brown | Writer | 668 | 167 | 0 | 1 | 2 |

All solved firsts are in Z408. BECAUSEITISSO starts at 19 and BECAUSEYOUWIL at 324. [Both recur in training](results/components/recovered.tsv). The first occurs 66 times in books, twice in Brown and once in the early letters. The other occurs 25 times in books. These counts are a reason to be cautious even about the few successes.

The below column counts strictly better texts, stopping at 32. Equal counts ties including the answer, capped to keep the combined count at most 33. Once there are 32 strictly better texts, equal is set to zero. Otherwise a worst-case rank at most 32 means that below plus equal is at most 32.

## What happens on Z32?

For each of the [four-change masks](sign-errors.md), keep the original order and visible letters. The [118 pairs of comparisons](results/components/target.tsv) measure how often each width lost the best score. The count includes two models, each with 19 open, 19 shared-key, 19 inventory, and two YOU AND cases. The extra forced letters in the last test are charged at the original reveal step.

| Test | Trials per model | General 32 | General 512 | Writer 32 | Writer 512 |
|---|---:|---:|---:|---:|---:|
| Open | 19 | 2 | 1 | 3 | 0 |
| Key | 19 | 12 | 3 | 12 | 4 |
| Inventory | 19 | 12 | 5 | 14 | 4 |
| YOU AND | 2 | 1 | 0 | 0 | 0 |

The narrow beam missed **56 of 118** optima and the wide beam missed **17**. Adding the key and inventory constraints can make an early attractive choice expensive later. This is the reason to search the constrained problem from the beginning. None of the 38 open winners admits the required reconstructed key. The scores agree on only **5 of 59** exact winners, including both that require YOU AND. One such agreement is HATIFYOUANDTHYRADIANSTINCHESRIVA. Even a recognizable fragment in the right place leaves the whole sentence unexplained. Both scores share most of their inputs.

## What was checked?

A letter is predicted using up to four consecutive visible neighbors on either side. A hidden letter breaks the context. Each reveal step depends only on the current guess and those earlier guesses inside its local window. Link these positions, split into connected groups, and keep the original relative order inside each group. The largest group contains twelve guesses.

Within each admissible row of the [key constraints](completion.md), the remaining letter choices are independent sets, apart from the possible requirement for an F or M somewhere. Track best and second-best separately according to whether that letter has appeared. Combine the flags by OR. Combine costs by addition. Compare different rows only after combining all their groups. In the control search the difference between the true cost and the minimum is a budget for excess cost. A component with 32 alternatives strictly below that budget by itself settles exclusion. Otherwise combine the small lists within the budget.

* [Lean statements](../src/Zodiac/Components/Statements.lean) and [proofs](../src/Zodiac/Components/Covers.lean) show that retaining k distinct alternatives at no greater cost for every discarded text suffices under repeated reductions, Cartesian products, flags and unions. The [partition proof](../src/Zodiac/Components/Partition.lean) justifies summing local terms and the lower-bound pruning condition. These generic theorems do not verify the executable or its tables.
* The [C++ code](../src/infill/optimum.hpp) adds the nearest integer to each negative natural log multiplied by 2³². Rounding can move the difference between two sums by at most the number of guesses in these units, relative to the unrounded costs supplied to this step. The smallest winner-to-runner-up gap is 63,694 units on controls and 4,344,560 on targets. No positive observed beam gap or second-place gap is within the 14-unit bound. This addresses quantization. It is not an interval proof of floating-point logarithms.
* [Independent rescoring](../src/infill/components.py) obtained identical integer sums for the winners, runners-up and known answers. It checks every beam winner against its original score and reconstructs a key for both finalists in every constrained case. [Tests](../tests/infill/components.cpp) compare against enumeration with changing reveal orders, ties, repeated rows, the F or M condition and deliberate cache collisions.

## Reproducing the comparison

Use the prepared frequencies, corrected counts-beam and counts-target tables and the same environment as the [infill study](infill.md). Run the following from the project directory after building the components target.

```sh
d=build/outputs/components
build/neural/bin/python -m src.infill.components prepare build/inputs build/outputs/infill "$d"
for m in general writer z408 z340
do
  OMP_NUM_THREADS=2 build/components "$d/$m.weights" < "$d/$m.queries" > "$d/$m.tsv"
done
build/neural/bin/python -m src.infill.components verify build/inputs build/outputs/infill "$d"
awk -F '\t' 'NR>1 && $1!="brown" && $10==$17 {print $10}' "$d/controls.tsv" | sort -u | build/occurrences build/inputs
```
