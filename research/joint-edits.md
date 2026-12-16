# How one more edit changes the apparent signal

Following the [joint-edits plan](joint-edits-plan.md), allow **one extra Y sign and at most one independent spelling error**. The [literal experiment](copied-sign.md) has one surviving deletion with perfectly spelled words. With the extra allowance there are **1,032** cases and 584,603 distinct X readings. This branch illustrates the price of insisting on an exact spelling.

## Scope

X = Z13 stays as printed, with all 13 signs in the rotation test. Drop one of the 32 printed Y = Z32 positions, including a possible singleton. Use the same [term lists](grammar.md) with AND or PLUS in either order. The 12,870 source forms have lengths 30, 31 or 32, distributed 3,812, 4,398 and 4,660. Permit one substitution, deletion, insertion, adjacent swap, or no change, giving exactly 31 letters. The grammar covers all 31 positions. The key maps signs to A–Z letters and is common to the two messages. Each letter uses a cycle of distinct signs of any size, with independent starts in X and Y. A sign removed from both messages has no evidential value. Impose no special links at this stage.

The [Python search](../src/runs/combined.py) first screens equal signs for equal letters. Among 111,266 surviving source histories, 111,061 distinct (site, Y reading) cases remain, then 14,745 pass Y rotations, then 1,032 can extend to X. These 1,032 have one history apiece, with 778 substitutions, 213 extra letters, 23 swaps, 17 missing letters and one exact reading. Cases cover 208 source wordings and 214 different forced X patterns. Of the 1,032, a total of 951 can assign eight different letters to the eight signs of X. The [site table](results/runs/combined/sizes.tsv) has every cut. Y6 alone supplies 752, Y14 supplies 145 and Y1 supplies 116.

The [C++ search](../src/attestation/combined.hpp) extends each key to the remaining signs of X by letter and checks their full joint cycles. The same X can appear with many Y readings. Grouping by the entire X collapses 2,712,824 pairs to 584,603 strings. With eight distinct X letters the figures are 1,776,906 pairs and 316,668 strings. The only extra link ever supported from the four proposals is K to W, in 119,745 pairs. The [structural bound](retention.md) explains why a link to a private surviving C, L or P would be impossible even without our grammar.

## Plausibility filters

Restrict in stages, first to source angle wordings no greater than a single turn (largest in the grammar 6¼), then require literal occurrences of the two unit words in order, then also require literal occurrences of the two preceding quantifiers in order. Word spaces are stripped. These substring tests can pass even when an edit affects a word boundary. They are deliberately weak.

| Filter | Cases | Sources | Forced X patterns | Pairs | Pairs with distinct X letters |
| --- | ---: | ---: | ---: | ---: | ---: |
| All | 1,032 | 208 | 214 | 2,712,824 | 1,776,906 |
| One turn | 119 | 47 | 48 | 258,072 | 153,758 |
| Also both units | 55 | 42 | 13 | 130,302 | 88,518 |
| Also both quantifiers | 43 | 35 | 11 | 101,081 | 67,982 |

Of the 55 with the two literal units, 34 produce the same partial X, `CA?I???H?N?CH`. Their unknown positions are correlated by repeats. The many possible Y terms behind one X pattern do not constitute independent support.

## Could X be read?

Use the [previously tested vocabularies](attestation.md) on the distinct X strings. Try a separate X spelling allowance of at most one edit. When indicated, permit at most one token of one or two letters. The letters in the printed keys never change in this vocabulary check.

* The 599 early types give no full literal split. With one edit, four strings split. Each needs multiple short tokens. All are from cases 281 or 528, derived from a source beginning THIRTY TWO RADIANS. One example is GO IF IF OF TO GO.
* The 31,092-type pooled vocabulary gives 256 distinct X strings with literal splits. Only two survive the short-token limit, DEW I BABY BAWDY and DEW IBN BY BAWDY. Both rely on case 837, `THREERADYIANSPLUSONEQUARTERINCH` after removing Y6. Neither is grammatical evidence for a message.
* Among the 55 cases in the third row of the table, even a one-edit allowance with the pooled vocabulary and short-token limit gives just one distinct X, `YAWIPEPOPTWYO`. Deleting the extra Y in the final word gives YA WIPE POP TWO. It pairs with cases 142 and 143. Only 142 meets the one-turn filter. There is no persuasive two-message reading in these results.

These filters miss names, inventions and many actual fragments of the solved ciphers. They cannot exclude an author who wrote outside this grammar, made different errors or used a different cipher mechanism. These are computational search counts. The separate Lean statements above concern structural consequences of specified assumptions.

## Reproduction

[Cases](results/runs/combined/cases.tsv) and [histories](results/runs/combined/paths.tsv) join by id. [Counts](results/runs/combined/counts.tsv) separate exactly eight X values from fewer, and each precise set of extra links. Id zero deduplicates X across all cases and ignores link distinctions. Columns ending in More count additional successes at one edit. [Selected readings](results/runs/combined/selected.tsv) include all exact pooled splits, near early splits and near pooled splits with the short-token limit. Edit value 2 means that the analysis found no split within one change.

```sh
time nice -n 12 python3 -B src/runs/combined.py data research/results/runs/combined
cmake --build build --target attestation_combined
time OMP_NUM_THREADS=5 nice -n 12 build/attestation_combined build/inputs build/outputs/spacing/terms.tsv research/results/runs/combined/cases.tsv research/results/runs/combined
ctest --test-dir build -R '^attestation_(combined|cover)$' --output-on-failure
PYTHONPATH=src/runs python3 -B -m unittest discover -s tests/runs -p test_whole.py
```
