# Can language alone predict which symbols the two short ciphers share?

Candidate banks make the answer depend on what gets submitted. Optimizing for a single high scorer also failed on many hidden examples. Here is a different comparison with all possible strings included. Set the primary test before computing the ranks.

## Main question

Fix the printed orders, the two sets of repeated positions and the two distinctive shared signs (the hook and crosshair). Do the letters associated with the actual placements of the shared A, E and M look more compatible across texts than the letters at other placements of the three capitals? Use all 2,730 ordered triples among singleton capitals of Z32, including the observed triple. Report its inclusive upper rank and the top score. Measure power on the existing 77 paired, artificially encoded extracts where we know that the texts have a common key. Keep both successful and failed controls in the result.

## Statistic

Choose a smoothed letter model P and let p be its one-letter distribution. For a complete assignment of distinct signs to letters, let T be the resulting text. Give the assignment weight

    P(T) times the product over signs s of p(letter of s) raised to (1 minus multiplicity of s).

Each independent sign gets one prior factor p. Each occurrence gets its conditional language probability divided by p. This is a specific model choice. It avoids assigning extra credit for a common letter merely because its sign occurs multiple times. If P draws independently from p, every sign is independently distributed as p after normalization and neither a repeated letter nor a proposed link gives an advantage. It does not implement a fixed rotation or reproduce a known historical key generator.

Normalize weights for each message separately, then project the two distributions onto the five shared assignments. Call the projections q and r. Compute

    sum over the 26^5 shared-letter strings of q(string) times r(string) divided by the five-letter product of p.

This is the ratio of total weight with the proposed links to that with independent keys. A value of one indicates no advantage in this model. It is a comparative compatibility score. It gives neither a probability that a solution is true nor evidence of any particular person's involvement.

## Calculation and checks

- Use [the earlier English and 1969 mixture](validation.md) with context truncated to two letters for the primary run. This permits exact summation for the two observed texts. Also test a one-letter context and four-letter context. Repeat with a larger book sample as sensitivity checks. Keep all settings separate.
- Sum over the private signs of Z13, retaining all 11,881,376 entries. For Z32, generate sequences with the designated repeated letters forced at their later occurrences. Each forced occurrence contributes its conditional probability divided by p. Use independent batches, track the effective sample size and rank uncertainty, and compare against the exact direct calculation with two letters of context. Test the summations against exhaustive tiny alphabets and independent-letter data.
- Compare against the other 119 ways to pair the same five positions. As a diagnostic, remove one shared link at a time. Keep these separate from the primary relocation test. A letter highly constrained by English can drive a score even when the other four add nothing.
- Use the same statistic to rank the true placements in [the planted examples](coupling.md). Include the independently encoded versions to expose selection effects. Their true plaintext strings and their distribution of key group sizes are hidden from the scorer. The examples overlap each other and are selected for feasibility. Report ranks descriptively and avoid interpreting them as independent trials.

These models accept arbitrary letter sequences, including unusual spellings. They keep the letter value of each sign fixed. Sign errors, alternate routes, word-level knowledge, and the July hint are distinct sources of information.
