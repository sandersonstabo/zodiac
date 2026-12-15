# Testing existing readings together

I compared 4,833 different short strings against four distinct direct readings of Z32. No pair shared a perfect key. Three came within one letter and 53 needed two. **The three near-matches are one coincidence seen several ways.** They all involve the same proposed Z32 text, entry Z32-08 in the [compiled audit](https://github.com/winchxyz/zodiac-z13-z32/blob/283893b0f6ebf50c8e84f2fa9a45e3311d04c398/results/audit/proposals.json). They all fail at the crosshair. The same four other signs account for each match.

The five-letter keys, in sign order `A E M [ z`, make the dependence visible. The long proposal gives `EMNVP`. Two short suggestions on the [Z13 wiki](https://zodiackillerciphers.com/wiki/index.php?title=Z13_Solutions) by the same contributor give `EMNVL`. A generated name-like string gives `EMNVR`. That string is absent from the narrower 67-entry group in the [historical review](history/review.md). These are mechanical properties of letter strings. They supply no identity evidence.

## How surprising are three?

Restrict both sides to exact fits to their own signs. Keep the hook and crosshair fixed and vary the assignment of A, E and M to three of the 15 capital letters that occur once on the long side. Across the [2,730 placements](layout.md), count each short and long text combination once.

| Statistic | Actual | Placements at least as high | Highest count |
|---|---:|---:|---:|
| Pairs within one letter | 3 | 269 | 43 |
| Distinct five-letter short keys within one, counted per long text | 2 | 416 | 11 |
| Ignoring just the crosshair, counting texts | 3 | 93 | 10 |
| Long readings with any near-match | 1 | 821 | 3 |

Dropping just the crosshair was suggested by the result. It is an exploratory comparison. The 120 permutations of the five labels and the seven alternatives keeping both short spacings are included in the [control table](results/history-controls.tsv). The actual placement ties or exceeds all six other spacing controls on pair count. The test uses small, selected lists and the different placements share input text. None of these fractions measures the probability of a solution.

## Selection and reading order

The combined collection takes 950 distinct suggestions of 12 through 14 letters from the [earlier wiki extraction](https://github.com/winchxyz/zodiac-z13-z32/blob/283893b0f6ebf50c8e84f2fa9a45e3311d04c398/results/audit/wiki_z13_entries.tsv) and [3,935 generated strings](history/strings.tsv), with 52 in both. The independent smaller sets are listed separately. The audit contributes five direct long entries made of exactly 32 letters, two of which coincide. The filters exclude digit-containing and multistep readings. Testing a proposal with a different rule cannot adjudicate its original rule.

[Full counts](results/history.tsv) include the [joint edit cost](coupling.md) for 20 route pairs. These cover reading either or both texts backwards, taking a linear stride of 19 or its inverse, and the diagonal move of [Z340's first section](../data/sources.md) or its inverse on one or both texts. The diagonal wraps within a one-row grid of width 13 and within a two-row grid of width 17, skipping the two missing cells of the shorter row. Its three possible horizontal offsets are tested. The 19 alternative routes gave no combined pair within two edits. The direct order was favored by how many of these proposals were constructed. The test cannot independently establish the correct route.

Use `build/history DIR`, then append `--controls` for the second output. Provide the above wiki extraction as w13.tsv and two headered, tab-separated files with an ID then the aligned text from the audit. For published.tsv use all uppercase alphabetic aligned strings of length 12 through 14. For direct.tsv require cipher Z32, kind direct, and exactly 32 uppercase letters. Repeated text is counted once. Source SHA-256 values are `e0277ec38a7b495a9126649142a22ca7b84378d10c4a36a4e496a7ea9c29fd26` for the wiki table and `8ad593b48494fa1fab5c7ee436dc007fe3984ca2cbcc5745c5778f75c4269205` for the JSON. [Tests](../tests/history.cpp) compare the indexed counts with direct enumeration and the diagonal route with all 153 initial Z340 positions.
