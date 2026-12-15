# Testing a shared substitution key on Z13 and Z32

Plan recorded on 2026-12-15 after looking at both layouts and before counting corpus matches. The earlier observation about column clustering is exploratory. The corpus test asks a different question. Do the actual cross-message equalities admit unusually many pairs of naturally occurring letter strings?

## Fixed model

Use the two canonical transcriptions in printed order, with one plaintext letter per sign, no slips or nulls, and different signs allowed to stand for the same letter. No rearrangements, suspect lists, topical filters or spelling corrections. Each sign has one value throughout both messages. The five shared signs are A, E, M, the hooked sign and the crosshair.

Use the training split of [PG-19](https://github.com/google-deepmind/pg19) in [this Parquet snapshot](https://huggingface.co/datasets/emozilla/pg19/tree/d2f3c93e25bc848bd62bec2aa27a6bec14f4faf4/data). Use only book text. Fold ASCII letters to uppercase and drop other bytes. Never cross a book boundary. Retain contiguous 13- and 32-letter windows satisfying the respective internal equalities. Count each distinct letter string at most once per length in the main test. Two strings can come from different books.

## Primary comparison

Fix the hooked sign and crosshair. Keep all Z32 repeats fixed. Reassign the three shared ordinary capitals A, E and M to every ordered triple of the 15 uppercase signs that occur just once in Z32. This preserves sign type and both within-message patterns. Under uniform relabelling of these 15 signs each of the 2,730 assignments has equal weight. For each assignment count distinct pairs of retained strings that satisfy all five cross-message equalities. A large count would indicate a better fit to this corpus. Report the inclusive upper-tail rank of the observed assignment divided by 2,730. Use 0.05 for this single reference test. The null concerns exchangeability of labels, which could fail for reasons other than a shared key.

## Diagnostics

- Keep all five shared positions fixed and try all 120 bijections. Also consider the six that fix both special signs. This isolates the order of the matches from their locations.
- Compare distinct counts with occurrence-weighted counts, whole-word fragments and separate runs on shards 0–10 and 11–22. For word edges, a non-ASCII-letter byte or the book boundary counts as a break. Require both ends in both windows.
- Check whether joint fits survive the per-letter capacities of the solved keys, ignoring the original glyph assignments. Report that separately from the free-key test.
- Verify direct matches independently. Check recovery on known positives and use negative controls before interpreting a negative result.

PG-19 is historical literature. It is a reference distribution for language patterns and a source of counterexamples. It does not model the author's intent or prove that either text is a quotation. These comparisons cannot identify a person.
