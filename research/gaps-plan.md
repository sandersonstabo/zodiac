# Do two matching signs predict a five-letter repeat?

The [overlap study](runs-plan.md) strongly favored X1–5 matching Y26–30 under one sign per short letter and error-prone cycles in Y. In particular the model readily suggests OFTHE there. The observed signs themselves only fix the second and fourth letters of that comparison. Test the model on the two solved messages before treating its inferred repeats as evidence for these three extra equalities.

## Known comparisons

Select literal 13-letter and 32-letter nonoverlapping passages from the same solved message. Use the [first observed sign for each letter of X](recovery-plan.md) throughout the short passage. The actual Y passage retains its original signs. Use reading order in both messages. Exclude the last 18 symbols of Z408.

Choose any five consecutive cells inside each passage. Require distinct signs within each five, the same signs at positions 2 and 4 across the two groups, and the remaining three Y signs absent throughout X. Other signs in the two messages can match. The preliminary count before scoring is 54 ordered source-site pairs in Z408, with seven true repeats, and 32 in Z340, with two true repeats. In reading order the positive substrings are ECAUS and EMOAT. They overlap other examples, limiting generalization. Distinct ordered site pairs count separately even if they have some of the same context.

Choose a single 13/32 context for each ordered site pair without using scores. Minimize the sum of the three absolute deviations in counts of distinct X signs, distinct Y signs and shared signs, relative to 8, 29 and 5. Break ties by the absolute deviation from five shared signs, then by the sum of the displacements of the two offsets from X1 and Y26, then by earlier short and long starts. Verify all qualifying pairs, the selection procedure and the truth labels independently.

## Predictions

Use the fixed inventories and fitted error rates from the [recovery test](recovery-plan.md), separately with each solved inventory. The borrowed inventory is the primary check. The source's inventory provides an additional favorable test that uses information about the known letters. Mark when a borrowed inventory makes the true pair unrepresentable. Use both corpora, both spans, and fresh phases. Start with 32 independent groups of 16,384 paths per known site, and 128 groups of 65,536 on the target. Report numerical uncertainty, half splits, convergence of the aggregate measures and agreement with the earlier target calculation. Refine influential comparisons if necessary.

Record the probability of a repeat, its decomposition into OFTHE, ONTHE, INTHE and all remaining values, and the probabilities of recovering the true five letters at each location and jointly. Keep conditional estimates after excluding OFTHE, then excluding all three common phrases from both positions. Measure match probabilities separately for each of the three nonidentical sign pairs. Keep the most common predicted equal word. For the target retain the highest ranking words describing any observed repeat and their unconditional and conditional masses.

Evaluate how often real matches outrank false matches using the area under the ROC curve, with ties split. Compare Brier loss against the constant forecasts zero and the observed proportion, and against the independent product of the three single-match probabilities. The latter product is a diagnostic since letters are dependent. Count false and genuine comparisons reaching the inferred target probability. Also show the location-specific results. This is a diagnostic of prediction on known texts. The eight model settings are related and the source-site pairs share data. No independence across them is assumed.
