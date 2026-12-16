# Searching constrained words jointly

The [unconstrained word searches](spacing.md) rejected their own best paths under the [four-correction key rules](sign-errors.md). This test restricts the letters before optimizing. The short text and two literal units are hypotheses selected from earlier studies. The purpose is to expose complete legal readings and understand whether plausibility ranking has discriminating power.

## Main comparison

Use all 19 masks, the existing disjoint [rows of letter choices](../src/infill/constraints.py), and the book, contemporary and writer distributions from the [vocabulary comparison](vocabulary-plan.md). Compute the exact total probability of legal **emitted strings**, counting all ways of inserting spaces. A spelling edit changes a token letter into a letter allowed by the row. The four hypothesized sign corrections stay fixed as a class. Do not allow a fifth. Report both unrestricted sign supply and requiring the sign inventory. For the latter use the first occurrence of F or M to partition the relevant rows, or an equivalent disjoint calculation.

For each placement compare the total under its allowed rows to the total under just its visible letters, using the same word model and the same spelling channel in numerator and denominator. Compare the gain over uniform letters. This ratio conditions on the placement-specific visible text. It does not assign a probability to the placement itself. The primary setting is the writer mixture with one optional substitution, a model chosen after its performance on the controls. Report sensitivities to exact spelling and to the other word distributions.

The main scoring model uses the clipped-window convention and may split the two unit words into other tokens. As a historical sensitivity check, start and finish on word boundaries, take RADIANS and INCHES as two whole literal words and allow a substitution only outside those words. Evaluate YOU AND at positions 6 through 11 in the two forward placements separately if supported. Requiring these words is an extra clue supplied to the search.

## Verification

For each score retain a path of greatest individual weight including its word divisions. Score its unspaced output again over all divisions. This is a lower bound on the best spelling after summing. A best individual path alone cannot claim optimality among strings or identify the writer. Recover a valid joint sign witness independently for each chosen output and reject violations. Compare the exact mass and best individual path with explicit enumeration on small nonuniform sets including concealed substitutions.

Prove the arbitrary-letter-set emission rule, the disjoint mass property and the effect of conditioning in Lean. Recheck the single string and fixed-position cases against the earlier implementation. Keep any new hypothesis suggested by optimized text distinct from evidence for it.
