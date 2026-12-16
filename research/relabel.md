# How often do wrong arrangements give the same answer?

**The model often returns I AM NOT ONLY MAN after we scramble the relationship between the two ciphers.** It remains first in four language models for 34 of the 120 assignments of the shared signs to their actual long-text locations. It also wins in about one of every six full shuffles. The short text, the anchors, the language models, the spelling allowance and the two unit words do much of the selecting.

I used the [comparison plan](relabel-plan.md) and changed Z32 alone. The first set includes the actual assignment, trial 74, and 119 alternatives. The second samples fresh singleton locations and labels with the three repeated pairs kept in place. The third shuffles all signs. Each trial searches all forward, disjoint placements of both units and all short keys within the allowances. A key needs at most four skipped signs over both messages. Two letters may differ between the intended short text and the key reading, including either anchor. The intended words NOT and MAN stay at the specified cells in every trial.

| Long text | Trials | Admits the phrase | Phrase wins | Phrase share at least as high | Any common winner | Common winner at least as strong |
|---|---:|---:|---:|---:|---:|---:|
| Five labels only | 120 | 74 | 34 | 32 | 58 | 32 |
| Singletons shuffled | 1,024 | 775 | 156 | 133 | 295 | 159 |
| All cells shuffled | 1,024 | 644 | 175 | 158 | 381 | 181 |

Each comparison must hold in all four models that score adjacent words. These four share training material and model structure. A win is the best text after summing its segmentations, breaking score ties alphabetically. A share is a score divided by the total score for the eligible texts in that trial. The last column requires the same winner in every model and at least the original phrase's score and share in each. No independence assumption or multiple-test adjustment was used. Here a shuffle shows how much the result depends on the observed long order. It cannot estimate the probability of a historical decryption.

The original 3,425,095 eligible texts are close to the median of 3,431,615.5 among complete shuffles. In 490 of those shuffles all four models assign at least the actual total score to the eligible texts. After removing the proposed phrase from both sides this happens 491 times. In the five-label test, the books model without a prompt picks I AM 46 times, ARE 36 times and HIM 34 times, all followed by NOT ONLY MAN. The other four cases start with AND or ASK. Much of the apparent agreement comes from the expression NOT ONLY.

## Reproduction and checks

Run from the project root with the [competition inputs](competition-plan.md).

```
OMP_NUM_THREADS=8 build/turn_relabel build/inputs/general-words.txt build/fills/sources.txt 1024 > research/results/turns/relabel.tsv
python3 -m src.turns.comparison research/results/turns data/raw/z32.txt
```

The [C++ grouping](../src/turns/relabel.hpp) numbers the nine letters occurring in either unit individually. It then numbers all other letters in order of first appearance in the short key. Relabeling those other letters preserves each ordered sequence of signs in the cycle test, up to a permutation of the groups. The language scores remain attached to each distinct spelling. Each candidate's eligibility is an OR over its classes of short keys. The 6,439,576 keys reduce to 265,564 classes and the 5,577,676 texts to 152,290 different sets of classes. The [test](../tests/turns/subsets.cpp) compares the costs before and after renaming against direct permutations, including shuffled examples. The [summary program](../src/turns/comparison.py) checks the observed assignment against the ungrouped computation for every model. They agree on the winners, eligibility, counts, ranks and ties. The shares agree to relative tolerance 1e-12. The ungrouped rerun reproduces its result byte for byte.

[Full trial table](results/turns/relabel.tsv) and [summary](results/turns/relabel-summary.tsv). Relative mass is in units of the unnormalized score of the proposed phrase. The all rows require each model to meet the indicated condition. The same winner rows additionally require agreement on the best text. The program uses the same relative tolerance for threshold ties.
