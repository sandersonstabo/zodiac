# How well can we recover an actual quotation?

The July 1970 letter gives us a test that does not require hypothesizing an answer to either short cipher. The [FBI identified the song](https://upload.wikimedia.org/wikipedia/commons/1/18/FBIZodiacFile3.pdf#page=241). If we knew the writer's intended source but searched only its printed wording, how often would we miss what appears in the letter?

## What the handwriting supports

The [December 1969 letter](https://www.zodiackiller.com/BLHR.html) and [July 1970 page three](https://www.zodiackiller.com/LL3HR.html) both show **victom**. The [first page](https://www.zodiackiller.com/LL1HR.html) contains **paradice**, which is also a literal reading in both solved messages. **Wateing** on page one and **shakeing** on page three both retain an E before ING, despite the two stems having different conventional spellings. Page three also appears to drop one P from peppermint.

These are useful positive examples for scoring. There is no evidence here that a recurring substitution applies to every instance of a letter. The December manuscript appears to read **lose** where the digital text reads **loose**, and part of a request for help is missing from that transcript. The [fourth page in July](https://www.zodiackiller.com/LL4HR.html) also allows a different reading of a word break near the end. The experiment preserves the electronic transcript so these differences are visible as sources of uncertainty.

## Retrieval with known wording

For every consecutive run in the quoted part of the transcript, find its least Levenshtein distance to **any substring** of the printed solo verses. Insertions, deletions and replacements each cost one. The answer can come from any verse and can be shorter or longer. Windows overlap heavily. Matches count positions in the letter, including refrains.

| Width | Windows | Exact | At most one | At most two | At most three | At most four |
|---|---:|---:|---:|---:|---:|---:|
| 13 | 1,254 | 435 | 627 | 816 | 961 | 1,088 |
| 32 | 1,235 | 178 | 271 | 358 | 452 | 546 |

Up to two changes recover 65.1% of short windows and 29.0% of long windows. Against each of 167 alternative excerpts from the same collection of operas, the corresponding maxima were 27 and zero windows. The median was zero for both widths. The longest matching run with the reference has 92 letters. Replacing the entire printed passage with the letter requires 292 single-letter edits using the normalization below. The two selections differ by whole phrases as well as spelling. Performance variants, memory, word choice and transcription can all contribute. The ratio of 292 to the source length cannot be used as an estimate of a cipher error rate.

**This is a test with visible letters.** In a ciphertext, a guess can fit multiple unknown symbols even when it changes most of the words. For instance, the [passage search](passages.md) accepts several other quotations as Z32 with zero changes. Use the direct wording test to decide which variants to try and the [planted trials](validation.md) to measure whether those variants can be distinguished.

## Reproduction

Run `build/quotation build/inputs` to regenerate the [counts](results/quotation.tsv). [The implementation](../src/quotation.hpp) updates a column of edit distances in a 64-bit word. Its [tests](../tests/quotation.cpp) compare against full dynamic programming for 2,400 different string pairs including lengths 1 and 64. Use the [same text normalization](passages.md) on these two selections, one line of space-separated words followed by LF.

- `books/published.txt` comes from the [Gilbert and Sullivan Archive libretto](https://www.gsarchive.net/mikado/mk_lib.pdf), PDF SHA-256 `be88def664c7adfe0f429828314e049f49d6efd1abb42e52f78a95e92c782fb4`. In `pdftotext -layout` 24.02.0 output, count LF-delimited lines starting at one. Join 292–301, 304–313 and 319–329, omitting choruses. The 309 words contain 1,315 letters. Normalized file hash `d4977a02ccbbfdf87f543fc801a6e84a201de5aa8a8b56910f8f148583e485c0`.
- `books/quoted.txt` uses [the July 26 transcription](https://raw.githubusercontent.com/doranchak/zodiac-killer-ciphers/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/docs/letters/1970-07-26-chronicle.txt) lines 16–36, omitting the postscript. The 296 words contain 1,266 letters. Normalized file hash `12c885378a3422dcd5095d82f80fe7fdb86b8c83c3931c3d44951e63889fdbbc`.
- For controls use twelve evenly spaced 1,315-letter excerpts per play in the [historical library](passages.md), including the first and last positions. Exclude the one excerpt overlapping the region of the song in *The Mikado* (zero-based interval from 7,000 up to 10,500). These lengths match the printed text. The controls test the size of accidental overlap within one repertoire. They do not represent a random sample of possible English messages.
