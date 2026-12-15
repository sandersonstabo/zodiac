# Sources and transcription choices

The corpus covers the four conventional Zodiac cryptograms in mailing order. The raw files contain case-sensitive ASCII identifiers for handwritten symbols, with one line per original row. Concatenate lines without separators. Preserve punctuation, letter case and backslashes. Each eight rows of Z408 form one of its three mailed sections. Z32 ends with a 15-symbol row.

| Sent | Ciphertext | Source line |
| --- | --- | --- |
| 1969-07-31 | [Z408](raw/z408.txt) | 162 |
| 1969-11-08 | [Z340](raw/z340.txt) | 161 |
| 1970-04-20 | [Z13](raw/z13.txt) | 164 |
| 1970-06-26 | [Z32](raw/z32.txt) | 165 |

All four strings come from [David Oranchak's Ciphers.java](https://github.com/doranchak/zodiac-killer-ciphers/blob/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/src/main/java/com/zodiackillerciphers/ciphers/Ciphers.java#L154-L165). Java escapes are decoded. The source also records older readings of the two short messages. We use its current readings throughout. In particular, `z` denotes the crosshair, `0` the circled figure in Z13, `[` the hooked mark and `?` a Z32 symbol. The character `8` is distinct from `0`. Treating the three circled marks as one symbol is a transcription choice. [A second comparison with scans](https://github.com/winchxyz/zodiac-z13-z32/blob/main/REPORT.md) uses the same convention. I checked the order and alignment of the two short messages against [the scans and photograph linked here](../research/layout.md). These visual checks cannot establish whether two similar shapes were meant as one sign.

## Accepted readings

- [Z408](solutions/z408.txt) uses line 154 of the same source, uppercased and wrapped at 17. Aligning just the first 390 characters with the raw text yields [all 54 key entries](solutions/z408-key.tsv) consistently. Applying them to the remaining 18 symbols yields EBEORIETEMETHHPITI. Its meaning is unresolved.
- [Z340](solutions/z340.txt) preserves the [archived reading](https://github.com/doranchak/zodiac-killer-ciphers/blob/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/docs/letters/1969-11-08-340-cipher-solution.txt), including apparent spelling errors and the archive's placement of LIFE IS. The [63 mappings](solutions/z340-key.tsv) come from [z340SolutionKey](https://github.com/doranchak/zodiac-killer-ciphers/blob/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/src/main/java/com/zodiackillerciphers/ciphers/Z340Solution.java). The message is in reading order. Direct alignment with the raw grid would give incorrect mappings because of transposition. See [the solvers' paper](https://arxiv.org/abs/2403.17350) for the route, corrections and ambiguities.

Both key files are headerless tab-separated symbol and letter pairs. Read the first field literally, including punctuation. For mailing context see [HISTORY's chronology](https://www.history.com/articles/the-zodiac-ciphers-what-we-know).

## Reading order and spelling experiments

[Z340 route](solutions/z340-route.tsv) lists one-based positions in the original grid in the order needed to reproduce [the text above](solutions/z340.txt). Start with the active rows of [Oranchak's transposition matrix](https://github.com/doranchak/zodiac-killer-ciphers/blob/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/src/main/java/com/zodiackillerciphers/ngrams/Periods.java#L238-L284). Move its six entries at output positions 301–306 just before the final five. This follows the archive's choice for LIFE IS. [The authors discuss this uncertainty on page 30](https://arxiv.org/pdf/2403.17350#page=30). Results near the end depend on that choice. The row wrapping in the route file serves readability only.

[Editing hypotheses](solutions/edits.tsv) give a cipher, one-based starting position in reading order, aligned literal letters, and a possible conventional reading. A dash marks a gap. These choices model ordinary guesses a researcher might make. They do not modify either solution file. In particular the recurrent spelling PARADICE may be intentional. For Z408 the list extends the spelling examples to cover IATHAE and SLOI. It leaves the grammar alone. Compare the differing [Harden worksheet and newspaper readings](https://zodiackillerciphers.com/408/key.html) and the [Z340 archive's more conservative reading](https://github.com/doranchak/zodiac-killer-ciphers/blob/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/docs/letters/1969-11-08-340-cipher-solution-corrected.txt).
