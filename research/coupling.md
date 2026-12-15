# What a shared key would buy

The [single-message experiment](validation.md) showed how quickly spelling flexibility adds competitors. A joint test can remove those competitors **if the shared signs really have shared meanings**. This is a check on a method with answers planted by construction. It provides no evidence that the writer chose this method in 1970.

## A blind ranking after the signs are assigned

I selected two nonoverlapping passages from the same solved message. Each short passage had to support the Z13 repeat counts. Its letters determined the five values of the signs shared with Z32. I shuffled possible long passages and took the first that could accommodate those values and its own three pairs. Of 80 eligible short passages, 37 from Z408 and 40 from Z340 had a partner under the first short assignment. All letter orders are preserved. The positions of the repeated and shared signs vary. The same passages can appear in more than one trial.

The scorer sees artificial signs and pools of guesses. The answers are included exactly once per side. All combinations are considered, including a correct short text paired with an incorrect long text and vice versa. The fixed-length Brown comparison has up to 8,193 × 8,193 possible pairs per trial. Local minimum costs remove incompatible pairs before scoring.

Numbers in the table are first places across the 77 **conventionalized** answer pairs. A target outside a model's edit budget is a loss. These are paired counts against ordinary English / later letter rivals.

| Treatment of the five signs | Strict | One change | Two changes | Up to two edits including gaps, fewer first |
|---|---:|---:|---:|---:|
| Treat the texts separately | 17 / 42 | 5 / 20 | 0 / 14 | 22 / 47 |
| Enforce five real links | 40 / 40 | 64 / 64 | 66 / 68 | 75 / 75 |
| Make one of the five links wrong | 0 / 0 | 40 / 41 | 63 / 64 | 67 / 68 |
| Enforce five links on independently assigned signs | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |

With the **literal** answers and a strict key, both sets of decoys gave 77 first places out of 77 when the five links were true. Without sharing there were 19 and 53. In the one-wrong condition the generator swaps one shared sign in the longer text with a private singleton having a different letter. A single correction recovered 76 and 77 first places respectively. The independent condition generates the second ciphertext anew with the same internal counts. For neither pool did the correct conventional pair survive the two-edit joint filter in that condition.

With a shared key and conventional text, exactly 40 true pairs were eligible under the strict test and 64 with one change. Against Brown there were no compatible rival pairs in those two tests. When spelling is conventionalized the two texts need not agree on the values planted from the literal spelling. Requiring four of five true links allows one more strict answer than requiring five. Selecting any four after seeing the data would create additional opportunities.

## Checking proposed readings

Run `build/coupling SHORT LONG` at the project root, supplying uppercase letters without punctuation. Each guess may deviate from the nominal length by one. The table reports the minimum number of edits for each subset of common signs. The value 3 means three or more. No route change is assumed. No candidate names are stored by the executable.

For every alignment, charge for the gap and the minimum number of local inconsistencies [as before](reading.md). Each shared sign has one occurrence on the long side and one or two on the short side. The short side has a set of equally cheap possible letters. If the two occurrences disagree, either can become the key value for one edit. If an occurrence is missing at the gap, it supplies no constraint. The singleton in the long text adds exactly one edit when its letter lies outside that set. The [implementation](../src/coupling.hpp) tries distinct alignments and chooses the least total. The [test](../tests/coupling.cpp) compares against direct enumeration and recounting of every repeated sign with 800 generated pairs, varying gaps, errors and the subset of common signs.

For the experiment pass `build/coupling` the same data directory as [validation](validation.md). [All rows](results/coupling.tsv) include the four-link comparison and optional language adaptations. The one- and two-change methods subtract six log units per correction from the general English score. Gaps also cost six. The additional staged methods first prefer fewer edits and then use the 1969 prose mixture. This last preference is exploratory. These planted pools cannot simulate the enormous number of possible guesses in an unrestricted historical search.
