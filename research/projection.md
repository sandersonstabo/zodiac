# Two unit words give an exact test on Z13

Given the assumptions below, **the entire 32-letter search for the two literal unit words reduces to three exclusions on the short reading**. C and H cannot occur anywhere in the proposed Z13 plaintext. D cannot appear at the doubled signs. These rules do not reject D everywhere. They do not assume English or attach a probability to a candidate.

## Which question does this answer?

Use [the transcriptions](../data/sources.md) in written order. Write X for a 13-letter reading and Y for a 32-letter reading. The sign labels in the transcription have no inherent letter values. Take one common symbol key and give the eight different Z13 signs eight different letters. X does not have to cycle through alternative signs. Require Y to cycle strictly, with the same reading possible using either of the two solved-key inventories. The two cyclic orders can be different. This is an intentionally strong sensitivity test of old sign counts. The historical writer could have changed them.

Require X1–5 = Y26–30 and, for six links, X6 = Y31 as well. This is an exploratory [run hypothesis](window-plan.md). Ask for the literal strings INCHES and RADIANS somewhere disjointly in Y, in either order. The [July postscript](https://www.zodiackiller.com/LL5HR.html) motivates the words, without proving their presence in the ciphertext. Do not require numbers. See [ordinary substitution and other cycling rules](units.md) for how much the answer depends on the model.

## How to check one candidate

Read off the eight letters in the following order. Positions are one-based. The last sign is the hook.

| Sign | A | N | 0 | K | E | z | M | [ |
|---|---|---|---|---|---|---|---|---|
| Read X at | 1 | 3 | 5 | 6 | 2 | 4 | 8 | 10 |

1. Check all copies of each sign agree. The repeated groups are positions 1 and 12, 3 and 11, 5 and 7 and 9, and 8 and 13. Check that the eight selected letters differ.
2. Use letters in `ABCDEFGHILMNOPRSTUVWY` for the actual inventories. In the floor experiment use A–Z, adding one sign only where an inventory had none. The first selected letter must be L, O or S.
3. The first three selected letters must be in `ADEILNORST`. Include the fourth for six links. These are the *doubled* positions. They consume two distinct signs per letter across both ciphers. The term refers to distinct signs, independently of how often the printed symbol repeats.
4. For INCHES alone exclude C and H everywhere. For both terms also exclude D on the doubled positions.

The [Lean statement](../src/Zodiac/Projection/Statements.lean) includes arbitrary X. [Necessity](../src/Zodiac/Projection/Required.lean) depends on the sign positions that could carry C, H and D and on available signs. The [construction](../src/Zodiac/Projection/Line.lean) always places INCHES at 12. It can put RADIANS at 20 for initial S and 18 otherwise. It supplies the entire Y and a shared key, with [the cycle checks](../src/Zodiac/Projection/Criterion.lean). These artificial completions prove existence. They supply no evidence about which position was intended.

## Exact number of distinct X readings

| Inventory | Links | Before terms | INCHES | Both terms |
|---|---:|---:|---:|---:|
| Actual | 5 | 222,066,432 | 113,218,560 | 88,058,880 |
| Actual | 6 | 86,362,416 | 49,533,120 | 33,022,080 |
| Floor | 5 | 872,182,080 | 527,446,080 | 410,235,840 |
| Floor | 6 | 265,446,720 | 175,815,360 | 117,210,240 |

For example, under five actual links with both terms, there are 3 choices for the opening letter, then 8 and 7 choices for the other doubled positions. There are 19 letters after excluding C and H, of which three have been used. The remaining choices are 16, 15, 14, 13 and 12. Multiplication gives 88,058,880. See the [pre-term counts](../src/Zodiac/Window/Counts.lean), [nested selection argument](../src/Zodiac/Projection/Stages.lean) and [numerical proofs](../src/Zodiac/Projection/Totals.lean).

The [C++ language calculation](../src/emission/window.cpp) scores each X once. The [book five-letter model](results/emission/projection-books5-reset.tsv) puts `ORIWASANATION` first with both terms. The [Brown five-letter model](results/emission/projection-brown5-reset.tsv) prefers `OUNDIFITISNOT`. Neither resembles a convincing response to the name prompt. Y contributes no language weight here. [Allowing one imperfect word](projected-spellings.md) substantially changes which short readings survive.
