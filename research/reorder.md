# What survives a change of reading order?

Suppose the writer used the same perfect cycle of signs for each letter in both messages, with fresh starts, then rearranged each text in some unknown way. Allow **any** permutation of either text. This deliberately gives the model every chance to fit. It says nothing about which reading route was used.

**The letters carried by A and M may not occur on any of the 24 signs unique to Z32.** Each sign returns in Z13. A return requires every sign of that letter to have appeared. All 24 other signs are missing there.

This condition survives every transposition. On the printed Z32 grid, only positions 8, 9, 10, 27 and 29 can therefore contain the letters assigned to A and M. These positions refer to the grid before undoing any rearrangement.

## Two messages admit a simple exact test

In a full turn every sign for a letter is used once. An incomplete final turn uses a consecutive subset. Thus, within either message, the frequencies of any two signs for one letter must differ by at most one, **including signs with zero occurrences**.

For two messages this condition is also sufficient. For each letter, mark the subset of its signs with the extra occurrence in the first message and the subset with the extra occurrence in the second. When all counts are equal, take the corresponding subset to be empty. Arrange the signs around a circle in four blocks.

1. Extra in the first message only
2. Extra in both messages
3. Extra in the second message only
4. Extra in neither

Each of the two subsets is now contiguous. Start each message at its subset, run the necessary number of full turns, then use its extra signs. The resulting sequences for different letters can be interleaved. This constructs the two orders. The proof uses the freedom to rearrange the text, so it does not certify any particular proposed transposition.

## How much does each message rule out?

| What varies | Mappings possible alone | Also possible jointly | Excluded |
| --- | ---: | ---: | ---: |
| Z13 | 178,506,250,000 | 178,506,250,000 | 0% |
| Z32 | 108,199,957,741,720,996,894,562,347,292,921,981,566,976 | 16,860,635,894,009,160,236,272,830,705,394,484,784,400 | 84.4172% |

These count assignments to the printed signs. Two permutations of a single assignment are counted once. Compare the [fixed-order results](reverse.md). With no cycling requirement at all, every mapping on either side admits an extension.

### Starting with Z13

The only internal requirement is that the triply used circled mark differ in value from the four singletons E, crosshair, K and hook. There are 26⁴ × 25⁴ choices. Write R for the set of letters used by the four repeated signs A, N, circle and M. Write K for the letter assigned to the K sign.

- Each of the 21 Z32-only singletons may take any letter outside R.
- Each of the three Z32 repeats must also avoid K, which does not appear as a sign in Z32.

There are exactly **(26 − |R|)²¹ × (26 − |R ∪ {K}|)³** extensions. The expression is always positive. In particular, the [two forbidden triples in printed order](rotations.md) cease to be exclusions.

### Starting with Z32

Every internal assignment is possible because the signs occur once or twice. Let D be the set of letters on the 24 Z32-only signs, B the subset on the three repeats, and S the set on E, crosshair and hook. Exclude the assignment if A or M carries a letter in D.

The circle must avoid D ∪ S. The N sign must avoid D. The K sign must avoid B and the circle's letter. Those three choices give exactly **(26 − |D ∪ S|) × (26 − |D|) × (25 − |B|)** extensions. Every positive count is between 44 and 15,000, inclusive.

As a check on the main reduction, the number passing the A and M test alone is 26³ × (26 × 25²⁴ + 26 × 25 × 24²⁴). The terms distinguish equal and different values for A and M. Just 1,122,763,427,776,470,089,465,856,000,000 of those assignments fail for lack of a value for the circle. That last group is tiny relative to the total.

The [counter](../src/reorder.cpp) tabulates the sizes of B and D while assigning the 24 signs. It then counts how many extra letters S contributes by inclusion-exclusion. Weighting by the extension formula gives the same 38,178,086,044,685,655,969,291,360,254,105,799,225,000,000 joint mappings as a separate count from the [core partitions](../src/keys.hpp). The [tests](../tests/reorder.cpp) also check the frequency criterion against literal permutations of two short sequences. See [the integer results](results/reorder.tsv).
