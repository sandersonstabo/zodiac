# Testing reconstruction before interpreting a completion

The [large families](sign-errors.md) leave a language problem even with a proposed short reading and both words supplied. Can a language model reconstruct unknown letters when given a comparable amount of true context?

Use the 19 patterns from [the Lean table](results/misprint/forced.tsv). Take every 32-letter window from the first 390 letters of Z408 and all 340 of Z340 in reading order. Assign one of the 19 patterns to each window by its zero-based offset modulo 19, restarting for each message. Reveal the actual letters at its fixed positions and hide the others. Also test one hidden letter at a time at the same positions. Compare with an equal number of windows from held-out Brown documents. As an additional short-text diagnostic hide Z13's eight first occurrences in the same positions in each of the 706 short windows. These are position masks only. The windows need not obey the same repeats, word boundaries, literal units, key or cycling rules. Do not enforce those in this test.

Train on unspaced uppercase letters with document boundaries respected. Use the [book sample](groups.md) and the earlier four-fifths of Brown. Exclude the letters and solved ciphers from general training. Draw random masks with both scattered and contiguous gaps. Choose the saved model by validation loss on separate material from the training split before examining cipher scores. The main comparison is a character model trained to fill gaps from both sides against simple letter frequencies and a smoothed short-context model trained on the same sources. Compare an additional writer adjustment from the 1969 letters and, separately, the opposite solution. Retain the original literal spellings as the primary targets.

Report top-one and top-five accuracy for individual missing letters, average negative log probability and how many entire passages are reconstructed correctly. For sequential filling, select a position from the mask alone, first preferring nearby observed characters, then the leftmost tied position. Use the true value for conditional probability measurements. Use predicted values only in search and report the width. Distinguish a correct answer first from a correct answer anywhere in the surviving list. No surviving answer is supplied to the procedure. Report errors as well as successes. The artificial passage tests overlap and are descriptive.

For the actual minimum mascot placements, require the correct signs to admit all proposed letters under the same rules. Keep unconstrained and constrained proposals separate. A proposed completion chosen to match the given positions and the learned style is exploratory. It would need independent support even if reconstruction worked well on known passages.

## Fixed evaluation details

- Use 13-letter masks with Z13 first occurrences hidden and 32-letter masks in TSV row order. Use all 706 short and 668 long literal windows and equal numbers of random held-out Brown windows. Use a deterministic seed of 20261215. Padding after a short passage supplies no letters.
- Use the 1,244 books with every 97th book starting at zero withheld for validation. Draw 80% of training examples from the remaining books and 20% from the four-fifths of Brown. Pool the two smoothed short-context transition tables with the same 80 and 20 weights. For a target, condition on the contiguous observed run on either side, with up to four letters in each direction. The letter baseline ignores both contexts.
- For adaptation, replace 25% of each short-context transition with the 1969 model. For the peer experiment replace 10% of those mixed transitions with the model from the opposite solved message. Recompute the conditional distribution. To adjust the neural output multiply its probabilities by this conditional distribution divided by the general short-context distribution. Renormalize. The writer experiments measure sensitivity to these fixed settings.
- Score each initially missing position with all gaps open, with just that letter missing and with earlier guesses restored to their true values in sequence. In sequential order compare the numbers of known immediate neighbors, then the numbers at distances two, three and four. Resolve equal scores to the left. For actual search retain 32 distinct partial completions at each step using accumulated log probability. Report any cases where a discarded branch still had enough probability to beat the winner. A beam win without a bound on discarded branches does not imply a global optimum.

## Scoring the 19 four-correction placements

Use the mask in the verified table and the same order for all trials at that placement. Do not reveal a future forced value during the search. Score using the probability of each actual letter, without renormalizing after a key rule rules out a letter. Use the following four comparisons with both the general and 1969-adjusted models.

- Open filling allows all 26 letters at the gaps.
- The key test requires the exact minimum corrections with any sign inventory.
- The inventory test also uses only signs that were actually printed.
- In the two forward placements test YOU AND at 6–11 under the inventory restriction. Score those newly supplied letters as guesses when they come up in the original order.

Use width 32 as for the passage test. Check sensitivity to a wider search and keep the largest surviving score discarded for each search. A better score at one placement than another need not imply a better fit to the ciphertext. Different amounts of information were disclosed and there is no probability assigned to the masks themselves. Use whole-text readings for checking plausibility, not to assert a historical conclusion.
