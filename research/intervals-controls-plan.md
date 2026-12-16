# Spacing controls tied to the solved ciphers

The [earlier plan](intervals-plan.md) fixes the interval tests and the priority of the 50 total-span threshold over the retrospective 63. The exact joint profile of the two short cryptograms is available. Use it to compare spacing on the archive with spacing under unrestricted order. These tests follow inspection of the real layouts.

## Samples

In Z408 use the first 390 cells with agreed key assignments. For Z340 use printed and decipherment order separately. Count matching contiguous 13 and 32 cell windows, including numbers of different symbols, exact repetition profiles and passing layouts. Within the same archived string count disjoint matching pairs. Do not invent rates for empty strata.

For the surrogate keep the actual positions and counts in the complete archived string. Sample disjoint subsets of sizes 13 and 32 and sort the chosen cells in their original order within each subset. Condition on the exact **joint** histogram of the two short messages. The numbers of signs with (short copies, long copies) equal to (1,0), (2,0), (3,0), (0,1), (0,2), (1,1), (2,1) must be 1, 1, 1, 21, 3, 3, 2 respectively. Each allowed pair of position subsets should receive equal probability. These are spacing controls, since sampling scattered cells destroys natural phrases.

Use a dynamic program over archived signs and remaining multiplicities. Weight a role of a short and b long copies by the number of ways to select those occurrences. Use exact integer counts to build the sampling distribution. In one experiment the subsets can interleave. In the other, select the short subset from the first half and the long subset from the second half to preserve a broad chronology. Use 2²³ draws per view and experiment with fixed seeds. Pair the two interleaved Z340 views using identical selected cell sets before reordering. For a uniform baseline shuffle both short texts independently, retaining all frequencies and roles. Report the sampling dispersion of rare event counts. Neither a small conditional fraction nor the product of the two fractions establishes a writer's intent.

## Measurements

Report the two endpoints of the [earlier plan](intervals-plan.md), sensitivity to each condition and the overlap of the two outcomes in the same trial. Record shared-sign coverage under all nonoverlapping blocks with lengths 10 and 9 in either order, and the number of unit-word placements which admit every short key. The real arrangement forces two shared signs in the first test and admits 38 placements in the second. These two additional measurements are exploratory. The lengths 10 and 9 arise from unit words preceded by at least three letters. That comparison does not require the actual preceding words to be numerals.

Cross-check the sampling weights on small strings by direct enumeration. Compare the two marginal layout distributions after shuffling with the exhaustive 900,900 and 13,592,880 cases. Use the tests to assess whether unusually wide spacing survives the actual order of the archived signs.
