# When the writer skips a symbol

The [NOT and MAN assumption](anchors.md) leaves A?MNOTONO?MAN. Call the two unknowns x and y. Test whether the same key could also produce both unit words in Z32. [The plan](turns-plan.md) lets the writer skip signs in an otherwise fixed cyclic order, starting anywhere independently in each message. A break counts a transition that fails to use the immediate successor. Skips count the unused entries between actual consecutive signs for the same plaintext letter. Passing over two signs is one break and two skips.

## Exact results

With the assignments for both long units included, Z13 alone incurs at least one skipped sign for A and two for N. Within this shared-key model [Lean proves](../src/Zodiac/Turns/Statements.lean) at least two breaks and three skipped signs. There are exactly [155 minimum cases spanning 22 fills](../src/Zodiac/Turns/Sizes.lean). For IR, the fill [proposed in earlier work](anchors.md), both texts together require four skips with a minimum of two breaks. Six of its 47 ordinary placements attain four skips.

[Lean proves both directions](../src/Zodiac/Turns/Four.lean) of the following rule for at most four skips. Positions are one-based unit starts in the unmodified long text. These are the only two branches.

| RADIANS | INCHES | Restrictions |
|---:|---|---|
| 5 | 15 through 21 | y = I and x differs from O |
| 5 | 22 or 23 | y = I and x = S at 22 or E at 23 |
| 24 | 11, 12, 15 through 18 | x = I and y differs from N and O |

The union contains 321 placements with a fill and 48 different fills. To obtain the [minimum of three](../src/Zodiac/Turns/Three.lean), retain only the start at 5, exclude A, M and N for x, and exclude S at INCHES start 21. The [independent calculation](results/turns/cost.tsv) optimizes both criteria separately on all 27,073 combinations. In one case the optima require different orders. With SN at 21 and 13, five breaks need 11 skips and ten skips need six breaks.

The calculation can ignore unassigned symbols. [Deleting signs](../src/Zodiac/Pruning/Bounds.lean) cannot increase either cost. To [restore them](../src/Zodiac/Pruning/Feasible.lean) give the still-unassigned repeated signs their own unused letters, then assign the remaining singletons a fresh letter in their order of appearance. At most 21 symbols are assigned by the three known pieces, leaving at least five letters available. This proves that the reduction works for joint upper bounds as well.

## Solved controls

For every pair of disjoint windows of lengths 13 and 32 sharing exactly five symbols, expose the short key and the long cells in each of the six IR layouts. Compare **the compulsory cost on the short side alone**. The projection retains long assignments that enlarge a cycle, even if the additional signs never occur in the short window. Use the [archived keys](../data/sources.md) throughout, including the first 390 cells of Z408. For Z340 reorder the signs with the accepted route for the reading-order comparison. No spelling normalization is applied here.

| View | Pairs times six | At least two breaks and four skips | Same, at most ten different short signs |
|---|---:|---:|---:|
| Z408 printed | 128,682 | 102 | 0 / 918 |
| Z340 printed | 105,600 | 0 | 0 / 5,076 |
| Z340 reading order | 121,356 | 2,640 | 1,289 / 12,930 |

See [known_short and repeated](results/turns/controls.tsv) for the count distributions. The short windows overlap across trials. None of the printed windows matches Z13's eight or fewer signs. All 102 qualifying printed Z408 cases have trouble on just one letter, whereas A and N both break under the short anchors. Looking at both texts instead of just the short one changes the comparison drastically. The loops through nearby windows and placements are descriptive controls. They do not produce independent tail probabilities.

```sh
build/turns > research/results/turns/cost.tsv
build/turn_controls > research/results/turns/controls.tsv
```

The [language check](fills.md) asks which of the two open letters are recoverable after allowing imperfect spelling.
