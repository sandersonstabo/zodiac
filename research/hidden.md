# Can we put the three letters back in Z32?

Cover the 15 upright capital letters occurring once in [Z32](../data/raw/z32.txt). Leave the two unusual shared signs visible. Give away that **three** of the covered letters appear in [Z13](../data/raw/z13.txt), without giving their identities. Out of 27,300 ways to choose the letters and positions, one passes the following rules. It puts **A at 9, M at 10 and E at 27**, numbering from one.

1. Both [alternating orders](ends.md) predict the five shared signs in their printed order in Z32.
2. There is a directed pair at distance one in both original messages and a directed pair at distance two in both. These may be different pairs.
3. Put the Z32 signs occurring once into two rows of 13. Some cyclic shift of Z13 matches at least four shared signs in their [singleton columns](alignment.md).

The [theorem](../src/Zodiac/Ends/Combination.lean) uses every shift. The constraints were assembled after looking at both messages. They recover printed glyphs. Their connection to plaintext is unknown.

## Separate tests

The choices are a three-element subset of the five Z13 capitals A, E, N, K and M, and three distinct positions out of 15. Equivalently choose 455 sorted sets of three positions and put any of 60 ordered triples on them. The hook and crosshair remain at Z32 positions 8 and 29. The optional width restriction puts all five in columns 8 through 12. The power-of-two observation is unused throughout the main calculation because it would reveal exactly which letters are shared.

| Restrictions in addition to four exact column matches | Any width | Width at most five |
| --- | ---: | ---: |
| None | 94 | 14 |
| Both spacings | 16 | 6 |
| Both orders | 7 | 3 |
| Both orders and adjacent pair | 4 | 2 |
| Both orders and pair at distance two | 3 | 2 |
| Both spacings and full list first | 4 | 4 |
| Both spacings and shared signs first | 2 | 1 |
| Both spacings and both orders | 1 | 1 |

No placement scores five. Every one of the 94 scores four with the fifth only one column out. With both spacings and shared signs first, the second possibility is A at 9, M at 10 and K at 31. Thus requiring the full-list prediction or adding the column width is enough to break that tie. The complete [table](results/ends/alignment.tsv) and [candidate list](results/ends/choices.tsv) give all comparisons from the [alignment plan](hidden-alignment-plan.md).

Without the alignment, width and spacings alone reduce 27,300 to 37. Adding both orders gives five. The [masked plan](hidden-plan.md) also gives a check on the earlier position result. If A, E and M are revealed in advance, the order alone allows 220 of 2,730 placements, its intersection with width allows ten, and its intersection with both spacings allows six. Width and spacings already pick out the correct placement on their own in that smaller problem.

| Letters and positions with both orders, both spacings and width | Maximum exact column matches |
| --- | ---: |
| A9 M10 E27 | 4 |
| A10 K25 N28 | 2 |
| A10 K27 N28 | 2 |
| A10 M25 N28 | 3 |
| A10 M27 N28 | 2 |

[Lean](../src/Zodiac/Ends/Blank.lean) proves the five possibilities including A's two positions. The [offset proof](../src/Zodiac/Ends/Offset.lean) explains the next reduction. The hook can match only at shift 5 and the crosshair only at shift 6. Therefore four matches require one of those shifts and all three capitals. Each sorted set of positions then determines all three labels, and the two shifts give disjoint sets of 56 and 38 placements.

Under the 120 permutations of Z13's five capital names, two give the correct letter on all three covered positions after applying the rules. These differ by exchanging the private N and K. Only the actual assignment also passes the Z340 comparison within one exchange. The [recovery table](results/ends/recover.tsv) includes the case of placing each missing letter given the other two. All three are individually forced in the original.

## Reverse implication

The same rules impose strong constraints on Z13. Take **any** rearrangement of the 13 cells in Z13. Require that the two special signs need different shifts to match the printed Z32, that some shift matches at least four signs, and that alternating on just the five shared signs gives the observed Z32 order. Then all of the following hold, even before imposing the two spacing requirements.

- The rearranged Z13 starts with `AE` and ends with `AM`.
- The qualifying shift is 6, so the first sign under the upper row is Z13 cell 7.
- Either the crosshair is at Z13 cell 4 or the hook is at Z13 cell 11.
- The matching adjacent pair is available as AM. The matching pair at distance two is available as E and the crosshair or as the hook and M.

The [reason](../src/Zodiac/Ends/Frame.lean) is that the inverse order forces the first appearances to be `AEzM[`. E is a singleton in Z13. In the singleton columns of Z32, A, M and E are in columns 6, 7 and 9. In the shifted Z13 every M must come after E. Wrapping the row puts E in one of the first two cells. A must occur before it, forcing E into cell 2. The A and M that match the columns therefore fall in cells 12 and 13.

Now impose the full-list prediction too. As the first two distinct signs are A and E, the interleaving starts with the last distinct sign, A, the next to last distinct sign and E. To obtain `[AMEz`, the last two distinct signs must be M and the hook. Removing the two signs absent from Z340 leaves **M last**. The Z340 prediction `AENzMK` ends in K. The [mismatch theorem](../src/Zodiac/Ends/Mismatch.lean) proves an exact fit is impossible under these assumptions. If one interchange suffices it must exchange K and M. This dependence changes the interpretation of the chronological near match. A single interchange is sufficient on the real data, but its location supplies no further confirmation.

## Reproduction

The [randomization and inverse checks](shape-order.md) examine sensitivity to rearranging the inputs. The [alignment enumerator](../src/ends/alignment.py) scores rotations for each placement directly. Lean uses the two possible shifts to cover the same search. Both use the raw printed order with the [documented transcription choices](../data/sources.md).

```sh
d=research/results/ends
python3 -B src/ends/hidden.py data "$d"
python3 -B src/ends/alignment.py data "$d"
```
