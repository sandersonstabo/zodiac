# Does spelling tolerance find the proposed changes?

The [spacing experiment](spacing-plan.md) gave lower average loss to the literal hidden letters when one substitution was allowed. Both solved messages improved and Brown worsened. This raises an exploratory question. Can the same channel locate and explain the specific changes in the [working correction list](../data/solutions/edits.tsv)? Earlier work has inspected this list. It is a set of proposals with uncertain causes.

Freeze the word counts and spelling channel. The generator only receives the literal strings, including the first 390 characters of Z408 and all 340 of Z340. For each complete window try leaving it unchanged or replacing one letter in any position by each of the 25 others. Sum over all spaces. Check the total of all single replacements against the channel's independently computed one-difference count.

At each position take a fixed centered 32-letter window beginning 15 positions earlier, clamped to the message ends. Rank positions within each solved message by the total posterior probability of a change there. Among letters different from the printed reading, rank by the probability of the revised string. Count conservative tied ranks. Use 13-letter windows beginning six positions earlier as a sensitivity check.

The main measurement is how many of the listed one-to-one letter differences are in the top tenth of positions and suggest the listed correction first. Count positions individually in multi-letter edits. Exclude insertions and deletions from the positive labels. Report all positions with a top proposed correction outweighing the unchanged explanation, replacements missed, and the leading unlisted suggestions. Compare BECAASE and the repeated PARADICE cases without treating a conventional spelling as proof that a different form was accidental.

Use every single window separately to check a second question. How often does the highest-scoring proposed substitution both outweigh the unchanged alternative and agree with a listed correction? Separate the best correction conditional on a change from the unconditional preference. These observations overlap. No independence assumption or significance claim follows.

For interpretation, apply the channel retrospectively to candidate Z13 and Z32 texts of known origin and label them clearly. Favoring a revised version of a proposal establishes neither the key nor a reading.
