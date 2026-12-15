# Dropping the old inventory constraint

The two [historical searches](results/exhaustive/target.tsv) have no shared top 1,024, even when either of the two scoring rules is allowed on each side. In [held-out controls](results/exhaustive/rank.tsv) many first-place readings also occur in the training split. The follow-up below keeps the two quantized scoring rules fixed and asks whether removing the letter capacities improves recovery or just produces more competitors.

## Primary comparison

Run the 46 controls from the [earlier plan](exhaustive-plan.md) in the original selection order. These controls were selected for the historical profiles. Each new search includes every previously eligible assignment, so the rank of a fixed true text cannot improve. Compare how many positions it loses, how much the candidate count increases and how often a first-place result is lost. Separate the 18 controls also found in training from the other 28.

For Z13 repeat the full-space ranking under each of two rules.

* Keep a perfect circular order for each letter but allow the number of homophones to change. Require an extension to Z32 under the shared-cycle rules.
* Require a fixed letter per sign and allow any number of signs per letter. Z32 imposes no additional constraint on Z13 in this case.

All searches here allow all 26 letters. Retain 1,024 strings each. The historical-profile rankings are already frozen. Measure their overlap with the new results, occurrence in training, and how much the score changes. For controls, report pessimistic ranks and the medians of rank inflation. For targets compare the leaders and leading groups. Aim for a second, independent check of each maximum. No exact dictionary test or suspect list enters the ranking.

## Context sensitivity

The preceding three words in the [April letter](https://commons.wikimedia.org/wiki/File:Zodiac-name.gif) suggest conditioning the start on MYNAMEIS. With these scores only MEIS affects the first four character costs. Keep the message length and sign order fixed. For real and book controls use the preceding four letters in the same source document when present. Compare paired ranks with and without that context. If the window begins too early omit it from the context comparison. This is additional information. Any target result assumes that the phrase continues directly through the dash.

Retain the same number of leading strings in each context run. Examine recurrence in the new results, then compare with the independent [postscript](clues.md) and the preexisting proposals. These are retrospective comparisons. Make no claim that the context or a particular substitution method is historically correct.
