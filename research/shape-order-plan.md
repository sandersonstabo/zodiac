# How easily can the masked capital result recur?

The [control on 27,300 placements](hidden-alignment-plan.md) leaves one when requiring both ordered spacings, both alternating predictions and at least four exact matches to one of the 13 rotations in singleton columns. Use exactly those requirements, without the column width and without the powers of two. Count **placements**, merging multiple qualifying rotations on the same placement. Also track the width-restricted results for comparison.

## Reorder Z13

Keep Z32 fixed including the visible hook and crosshair. Permute the 13 printed cells of Z13 preserving the count of every sign. There are 13! / (3! 2! 2! 2!) = 129,729,600 assignments. Count the distribution of the number of surviving placements, the fraction leaving exactly one, the fraction admitting the actual positions with the actual letters, and the fraction uniquely recovering them. Report the subset fixing the hook and crosshair positions in Z13, the subset fixing the three circled signs, and the subset fixing all five of those sites. Also report the case retaining which printed sites have single, double or triple signs. When the two visible marks align to the same shift, a candidate may pass with just two capital matches. When a capital has more than one matching shift, count the placement only once. Cross-check the result against direct enumeration on small subsets.

The combination of these checks was selected using the real target. In particular the target is a uniform draw from none of these models by necessity. Do not interpret uniqueness among hypothetical capital placements as a probability, and do not multiply any two of these sensitivities.

## Control against solved fragments and the other message

Repeat the same check for the 55 literal 13-letter fragments in the solved ciphers with the same letter multiplicities. Retain the Z32 mask and map the triple to the circled sign. For each fragment, in all 12 ways choose two distinct singletons to play the roles of the two visible marks. Any ordering of the remaining singles and of the doubles gives the same number of placements by relabeling. Report the distribution of that number and cluster hits by source and short start, including starts that have no hits. This is a comparison to the shapes of English fragments.

As an alternative perturbation keep Z13, the 15 capital positions and the Z32 repeat positions fixed. Put the hook and crosshair on any ordered pair of the 11 remaining singleton cells. Recompute the number of passing placements. When assessing width take the actual inclusive span of all five columns, allowing any five consecutive columns.
