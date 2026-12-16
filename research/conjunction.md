# What does AND actually determine about Z13?

Two phrases force different letters at X8 and X13. **Both positions are N for ONE INCH AND A RADIAN and R for TWO RADI?NS AND AN INCH.** No short reading can work for both. Even if an independent source supplied the entire short text for the second case, the spelling of the other text would usually remain ambiguous.

These are deductions from the conditional [grammar](grammar.md) and [spelling](grammar-edits.md) experiments. The signs are those of the [local transcriptions](../data/sources.md), in printed order. X is Z13 and Y is Z32. Positions here start at one. None of the statements establishes which encryption rule or phrase the writer used.

## Complete description

Start with eight different letters in the order of the eight signs `AN0KEzM[`. Write them as u, v, w, t, e, z, m and f. Reading out the signs of Z13 gives **u e v z w t w m w f v u m**. The observed common alphabet is ABCDEFGHILMNOPRSTUVWY. The expanded alphabet retains all 26 letters by adding a minimum of one sign per letter to each profile. All three conditions in a column apply together.

| Restriction | ONE INCH AND A RADIAN at Y9 | TWO RADI?NS AND AN INCH at Y7 |
|---|---|---|
| Fixed values | u = O, m = N | u = O, m = R, f = W |
| Letters excluded from all eight | A D C H | N C D H and the letter at ? |
| Pool for u, v, w, and also t with six links | E I L N O R S T | E I L O R S T |

For the damaged reading the allowed replacements of A at Y14 are G, M and V on the observed inventory, and G, J, K, M, Q, V, X and Z on the expanded one. This site corresponds to the same sign as Y6. The exclusions also mean X cannot contain NAME under either wording, even spanning a word boundary.

The [criterion](../src/Zodiac/Conjunction/Criterion.lean) proves necessity and sufficiency. Every selection following the table extends to at least one whole Y satisfying the prescribed phrase, both inventories and the copies at Y26. The [separation](../src/Zodiac/Conjunction/Limits.lean) and [totals](../src/Zodiac/Conjunction/Totals.lean) theorems concern distinct short readings, irrespective of how many completions each one has.

| Inventory | Links | Exact phrase | Per allowed replacement | Damaged phrase, distinct X across replacements |
|---|---:|---:|---:|---:|
| Observed | 5 | 514,800 | 19,800 | 26,280 |
| Observed | 6 | 158,400 | 5,400 | 6,600 |
| Expanded | 5 | 2,203,200 | 67,200 | 81,600 |
| Expanded | 6 | 489,600 | 12,600 | 14,400 |

For example, after fixing O and N there are 6 then 5 choices for v and w in the first column. Four more letters are needed after those two. From 21 letters subtract four excluded and four already used. That leaves 13. The product 6 × 5 × 13 × 12 × 11 × 10 gives 514,800.

## What an independent identification of X could settle

The [missing letter theorem](../src/Zodiac/Ambiguity/Exhaustion.lean) says that for any X compatible with even one damaged variant, **exactly those replacement letters absent from X** are possible. For example, to force G using the observed inventories, X must include both M and V. This changes Y at two sites when we change the missing letter, and the rest of Y can also differ. Only the existence of an extension is required.

| Inventory | Links | One option | Two | Three | Four | Five | Six | Seven | Eight |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Observed | 5 | 3,240 | 12,960 | 10,080 | 0 | 0 | 0 | 0 | 0 |
| Observed | 6 | 360 | 2,880 | 3,360 | 0 | 0 | 0 | 0 | 0 |
| Expanded | 5 | 0 | 0 | 0 | 0 | 6,720 | 30,240 | 34,560 | 10,080 |
| Expanded | 6 | 0 | 0 | 0 | 0 | 0 | 3,360 | 7,680 | 3,360 |

Only 12.33% or 5.45% of the observed short strings, weighting them equally, resolve the spelling. With expanded inventories this is impossible. The rows sum to the distinct counts in the last column of the first table. Multiplying each cell by its number of options and summing gives the number of replacements times the count for one replacement.

The [general counting proof](../src/Zodiac/Ambiguity/Count.lean) arranges nested sets of eligible letters in increasing order. It counts unused options in two groups depending on membership in the replacement alphabet, using distinctness to subtract previous choices. [Tally](../src/Zodiac/Ambiguity/Tally.lean) maps that count to distinct X, and [Distribution](../src/Zodiac/Ambiguity/Distribution.lean) proves both tables for the damaged family including the zero tail beyond eight. The [claims](../src/Zodiac/Ambiguity/Statements.lean) quantify over all words and all positive option counts. The unbounded set of unrelated words with zero options is outside these tables.
