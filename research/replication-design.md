# Replication protocol

Recorded 2026-12-15 after seeing the PG-19 result and before scanning the replication text. The PG-19 primary rank was 61/2,730. It fell to 503/2,730 when weighting occurrences. Repeated single letters, including strings of Xs, appear in the input. The two corpora will share a language and may share quotations, so the second test concerns robustness across genres.

Use Matthew Gentzkow, Jesse M. Shapiro and Matt Taddy, [Congressional Record for the 43rd–114th Congresses: Parsed Speeches and Phrase Counts](https://data.stanford.edu/congress_text), Stanford Libraries, 2018. Select the bound-edition speeches from Congresses 43 through 90 inclusive, ending before the two mailings. Use only the speech body and treat each speech as a separate document. Keep the ASCII normalization and both ciphertext patterns unchanged. Group Congresses 43–66 and 67–90 for the split diagnostic.

The primary comparison remains the upper tail for the number of distinct pairs among all 2,730 assignments in the [original design](joint-design.md). Call a primary rank of at most 5% in the second corpus a replication of that rank criterion. Report all ranks even if the direction changes. Also report the exploratory diversity filter from PG-19, at least five distinct letters in the short string and eight in the long string. No claim of decoding follows from passing these tests.
