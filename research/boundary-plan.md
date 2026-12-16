# Preserving the space after IS

Of 42 Brown training strings where IS runs up to a word break and the next token starts with ARM, 41 contain HIS immediately before the break. The other occurrence also occurs within a longer token. This matters when a four-letter memory sees ISAR just before the third letter of the candidate short message. The [earlier model](trigrams-plan.md) erased every space.

Keep the language factors from cell five onward identical to the earlier span-five models, which retain up to four preceding letters. Modify only the initial four. Compare two new conditions to the earlier reset and MYNAMEIS conditions.

- **Start** conditions on the first letter beginning a token. At each of the first four positions, for the given prefix u starting at that token, count training extensions by one letter. Add the reset probabilities times eight as prior counts and normalize.
- **After IS** applies the same rule using only token starts immediately following the complete token IS, smoothing by eight times the start probabilities. Thus HIS ARM and DISARM cannot enter these immediate counts. The broader smoothing levels can still contribute.

Count within each document after joining the letters of its tokens. A token contributes a start at its first letter even if the next four letters cross several words. In Brown remove the final tag suffix, keep alphabetic letters and drop empty tokens. Use the existing space-retaining book inputs. Treat a writer token as the alphabetic characters within a whitespace-delimited token and use the same seven early letters. Interpolate each source separately before taking the original 75/25 mixture. Check the use of word starts by comparing the next four letters on each unseen Brown token after IS. Also check the first four letters of suitable held-out solved-message passages after IS where the transcription supplies word breaks, if available.

Report conditional mass and changes in probability of NOT and MAN, ranks among the same 16,384 pairs, and the contribution of the two R assignments. Compare absolute gains and ranks with and without the word break. Require the two algorithms to agree on the anchor weights. Neither of these variants requires word breaks around NOT or MAN.
