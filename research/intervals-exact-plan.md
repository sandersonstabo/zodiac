# From estimates to exact counts

The [sampling study](intervals-controls-plan.md) turned up a tension between fitting many pairs of unit words without touching a shared sign and always touching at least two once the lengths increase by three. Under uniform shuffling 1,267 of 8,388,608 samples pass both tests. Of those, 29 meet the general long-span criterion and ten the stricter one. No shuffle also meets the short-span criterion. The question is how many **different arrangements** would do this.

Treat the five shared positions on Z32 as a set and the three pairs there as interchangeable. Every such arrangement admits the same number of labelings. The short side can then be counted separately. An initial gap calculation found 45,620 sets hitting at least two cells in every 10+9 placement. Only 408 allow 38 or more 7+6 placements outside the set even before checking repeated letters.

1. Prove what gaps are possible under the two restrictions and check the count by independent methods. Evaluate 7+6 and 10+9 in both orders, keeping the fixed pairing of each word with its length.
2. For every one of the 408 sets, count the pairings admitting at least 38 choices of the word positions. How much does adding the long-span test matter? Also count every set satisfying the 10+9 test with each long-span test, leaving aside 7+6.
3. Compare the actual five cells against all others, conditioning first on the actual repeated pairs and then only on their order or their spans. Look for typicality within those classes. Examine reversals of each unit separately to assess dependence on the specific letters in the two words.

The thresholds are retrospective. Report joint frequencies as descriptive counts in a specified model. They cannot be used as calibrated evidence for intentional design. A successful layout leaves the plaintext unspecified.
