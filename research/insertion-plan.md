# Inserting letters in printed order

The [two estimators](emission.md) disagree on the winning route in one combination. At span five in the book mixture, assigning signs on the page using the Z408 inventory puts the native stride pair ahead of printed order in the separate fits. Its estimated relative standard error exceeds 20%. The page correction in that calculation uses importance weights only once, after a complete assignment has been drawn using uniform sign choice.

Keep the same target law. While assigning letters in candidate reading order, place the occupied cells into printed order at each step. For each letter let F(S) be its sign-pattern probability on just the occupied printed cells S with that letter. For a proposed insertion at i use F(S ∪ {i}) / F(S) as its weight multiplier times the next-letter language probability. This ratio can exceed one. Multiply all updates to recover the same terminal mass by [telescoping](../src/Zodiac/Emission/Schedule.lean). Restore the full printed cycles before matching the separate fits. Recompute the 10 page comparisons with 128 groups of 12 batches of 16,384 particles, seed 884889611, and repeat with the Brown span-five model, seed 17537551. Include the identical printed-order case as a check.

Compare the native pair to printed by log joint probability, with uncertainty from independent groups. Report the share of a single largest group and the range under deleting one group. Report all ten combinations, including ambiguous or adverse outcomes. The new estimator uses information about the page throughout a draw. Any precise disagreement would need investigation in the implementation.

```sh
build/emission_merge books 5 all 16384 12 128 884889611 insertion
build/emission_merge brown 5 all 16384 12 128 17537551 insertion
```
