# Do word boundaries make the two readings more useful?

One of the top unspaced readings joins DEMOC with RADIANS. If the postscript gives two complete words, those five preceding letters cannot earn credit for starting a different word. Repeat [the full search](unrestricted-plan.md) with the same key restrictions. Reset the language model at each supplied boundary. In a second pass also reward endings at each such boundary. Preserve the original spelling even when an edit would improve a score.

Use the same two five-letter models and their training documents. At a known word start use the [word-start tables](boundary.md). Score a known word ending by the fraction of occurrences of its suffix that end at a token boundary. Back off by dropping letters from the left at strength eight, down to the overall rate of ends. With a known start at most four letters away, use an additional count conditioned on that start, with the same smoothing. Estimate endings on the general text and early letters separately and average with weights 3/4 and 1/4. The resulting score is a ranking heuristic. It cuts context and includes no penalty for unknown spaces or reward for a specific ordering of supplied words.

## Known answers

Begin with all 273 [masked cases](blocks-controls-plan.md). Take two disjoint spans of whole words in Y with no hidden letters. Minimize the sum of the absolute differences between their lengths and six and seven respectively. Resolve ties by the four left-to-right endpoints. If only one word is available, use it by itself. A span may contain several words. Use only its outer boundaries. Also mark the ends of X and Y where the actual text supplies spaces or ends. Keep the last LIFE IS DEATH as printed in the solved transcript. Record the working segmentation of Z408 and verify every letter against its key. Boundaries represent a human reading and neither cipher encoded explicit spaces.

Compare the original continuous model to three variants. Mark only the outer boundaries, using both starts and ends. Mark all selected boundaries using starts alone. Finally use both starts and ends at all selected boundaries. Use the same literal top-eight comparison, and report gains and losses in exact recovery as well as correct groups and gaps in score. Keep the cases with hidden transcription changes visible. These controls are correlated and easier than the problem.

## Short ciphers

Treat both ends of each message as word boundaries and give both units their own boundaries. Run the last variant in both corpora on both inventories, initially with a normal word start on X. Test a preceding standalone IS separately. Inspect leading pairs, recurring pieces and the visibility of plausible quantity words in each gap. Count no agreement inside supplied letters as a discovery. If the known-answer comparison shows that requiring boundaries hurts recovery, keep these as diagnostic rankings only.
