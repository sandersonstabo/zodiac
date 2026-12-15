# Can inferring spaces help with imperfect spelling?

This is an exploratory follow-up to [recovering hidden letters](infill.md). The available passages have been used repeatedly. Keep the same positions, the literal spellings and the same Brown windows. Use no solved or transcribed texts in training.

## Missing text

Draw words independently at their empirical rates in the PG-19 training split of the existing capitalized book tokens, adding one occurrence of each single-letter token to give every text support. Use an independent random starting character in the resulting stationary letter stream. Permit partial words at either edge of a window. A suffix, prefix or internal substring has weight proportional to the sum of counts for every way it can occur at the corresponding edge. Do not require any guessed spaces to match historical punctuation.

Compare exact emission with a channel that with probability one half substitutes exactly one letter uniformly among all positions and 25 alternatives. Count a change in a hidden position when marginalizing even though its effect is invisible. This tests an allowance for one discrepancy without assuming whether it comes from the writer or a later step. Neither the spelling model nor the independent-word model is established historically.

Primary measurement is conditional negative log likelihood of the literal missing string per hidden letter in the 668 solved 32-letter tests. Obtain it by summing over segmentations, including boundary ambiguity, with and without all hidden positions revealed. Repeat at 13 letters and on Brown. Compare with the existing letter models using their probabilities under the fixed restoration order. Report separately by solved source to expose effects of repeated phrases. No new fitting to these passages.

For actual recovery, start with the most probable single segmentation and compatible spelling event. Check the score for its output after summing all explanations. A different output can be supported by more weaker segmentations. Seek a bound on every competing output by summing maxima within each segmentation. Count correct letters, complete matches, gaps in the certificate and, where available, the result after optimizing over spellings with segmentations marginalized. Check small cases against exhaustive enumeration including partial boundary words. Formalize the decomposition, spelling probabilities and bound in Lean. Keep numerical and formal evidence separate.

## Short ciphers

Only after the masked comparison, use the 19 fixed long masks as an exploratory check. Mark any proposals violating the key and inventory restrictions. A good language score is insufficient to establish either reading. Any later test that conditions on the clue words as whole tokens, treats the 13 letters as a complete phrase or introduces a different spelling channel will be labeled separately.
