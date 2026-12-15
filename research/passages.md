# Were the short messages copied from known texts?

**No nonoverlapping pair of complete-word passages fits the direct reading within two changes.** A stand-alone match for the 32-symbol message in *The Mikado* concerns tracing ancestry. It has no independent link to the 13-symbol message or to the supplied postscript.

## Why test these texts?

- In the [22 October 1969 Examiner clipping](https://www.mostrodifirenze.com/wp-content/uploads/2025/03/22-ottobre-1969-Donald-CB-Marsh.jpg), D. C. B. Marsh challenged the writer to include his name in a cipher and quoted Poe. The [April 1970 manuscript](https://www.zodiackiller.com/MyNameIsLetter.html) asks whether the earlier cipher was cracked and introduces Z13 as a name. Neither item establishes that the writer saw the other. Poe's [essay](https://www.eapoe.org/works/essays/fwsw0741.htm) and *The Gold-Bug* make natural tests. A link to the essay has [already been proposed](https://www.zodiacciphers.com/zodiac-news/the-clues-in-edgar-allan-poes-essay).
- The FBI laboratory reports of [28 April](https://upload.wikimedia.org/wikipedia/commons/1/18/FBIZodiacFile3.pdf#page=171) and [20 July 1970](https://upload.wikimedia.org/wikipedia/commons/1/18/FBIZodiacFile3.pdf#page=231) record the lack of decipherment for Qc46 and Qc51 respectively. The [10 August report](https://upload.wikimedia.org/wikipedia/commons/1/18/FBIZodiacFile3.pdf#page=241) connects the later letter to Qc51 and identifies the Ko-Ko song in Qc54 and Qc55. Its Act II attribution for another passage is tentative. Compare the worksheets in [volume 5, page 194](https://upload.wikimedia.org/wikipedia/commons/7/77/FBIZodiacFile5.pdf#page=194) and [page 170](https://upload.wikimedia.org/wikipedia/commons/7/77/FBIZodiacFile5.pdf#page=170). Page references count the PDF sheets including covers.
- *The Most Dangerous Game* is a thematic lead from Z408. The wording could derive from other media. A distinctive quotation of Connell is unestablished here.
- Fourteen letters and both longer decipherments supply same-writer candidates, subject to disputed attribution and transcription errors. Later letters could repeat earlier wording. They are retrospective evidence only. Other plays and stories provide opportunities for incidental matches. They have unequal lengths, so compare counts with their scan sizes.

## What passes?

[Scanner](../src/passages.hpp) and [results](results/passages.tsv). There are 1,134,591 A–Z letters in 40 documents. No passage crosses a document boundary. Both edges must be word breaks for the complete-word set. This can still join lines of dialogue or two speakers. All counts are occurrences, including repetitions.

| Target | Candidate letters | Complete-word windows | Exact | One change | Two changes |
|---|---:|---:|---:|---:|---:|
| Z13 | 12 | 61,178 | 0 | 88 | 359 |
| Z13 | 13 | 60,994 | 0 | 3 | 140 |
| Z13 | 14 | 60,479 | 0 | 63 | 46 |
| Z32 | 31 | 60,169 | 0 | 1,014 | 17,422 |
| Z32 | 32 | 60,900 | 9 | 653 | 9,996 |
| Z32 | 33 | 60,458 | 0 | 101 | 3,127 |

Across arbitrary cuts, none of 1,134,111 width-13 windows and 329 of 1,133,351 width-32 windows fit exactly. The nine whole-word Z32 hits comprise one in *The Mikado* (letter 4,576), two in *The Gold-Bug*, four in other plays and two in other Poe pieces. One falls in a discussion of how to read a cryptogram. This is a coincidence that a story-based interpretation could easily exaggerate.

For the joint test, one key must work on both sides for each pair. We allow two changes **total**, one gap per side at unequal lengths and ties at repeated signs as in the [joint scoring rule](coupling.md). Intersecting spans within a document are ineligible. The 20 [reading orders](../src/routes.hpp) include the direct reading. Lookups use the unmodified signs.

| Search | Passing occurrences | Distinct ordered texts | Within one change | Exact |
|---|---:|---:|---:|---:|
| Direct, complete words | 0 | 0 | 0 | 0 |
| Direct, arbitrary cuts | 1,241 | 126 | 0 | 0 |
| All orders, complete words | 1,500 | 16 | 0 | 0 |
| All orders, arbitrary cuts | 15,062 | 1,415 | 149 | 0 |

Every complete-word pair comes from repeated singing syllables in *Patience*, *The Pirates of Penzance* or *The Mikado*. Among arbitrary cuts, only one of the 149 one-change fits has at least five distinct letters on **each** side. It joins a partial phrase in *Princess Ida* at letter 2,534 to a partial sentence in a different author's story at 25,198 with the inverse diagonal order and a gap. This diversity check is retrospective. No pair joins two texts from the letter and decipherment group. Flexibility creates accidental fits with poor context even inside a small, historically motivated library.

## Reproduction

Run `build/passages build/inputs/texts.tsv build/counts.tsv > build/pairs.tsv` from the project root. Append `--words` before the redirection to skip mid-word starts and ends. The count file is for direct reading and separates whole words from the remaining spans. The pair file gives one-based offsets in the compact letters, lengths, boundary flags, minimum independent cost and minimum shared cost. Group spans by their extracted text to count distinct pairs. Running the word-only search independently produced the same rows as filtering both boundary flags.

The local input is UTF-8 with one title, a tab and one space-separated uppercase text per line. SHA-256 is `f051a9576fd2360d493b3bb4495dd3ec7a7007ebe917df60681ceb83319186d3`. Text extraction is by one-based source line, inclusive at start and exclusive at the next start. Retain headings and speaker labels. Apply NFKD, strip combining marks, join apostrophes (including right single quotes) and ASCII hyphens between letters, uppercase and split at runs outside A–Z.

1. [Connell](https://en.wikisource.org/w/index.php?title=O._Henry_Memorial_Award_Prize_Stories_of_1924/The_Most_Dangerous_Game&oldid=12072546), HTML snapshot SHA-256 `b493b2b6186296a215ca60f21459e123e2b08271666c4e2732d1d423c03aecfc`. Use the visible paragraphs of the story, lines 523 through 934, excluding styles and scripts.
2. [Poe, July 1841](https://www.eapoe.org/works/essays/fwsw0741.htm), HTML snapshot `8582d0ea481b53378e7c98a9eba64c814373bd4cb70fa1095b22c102ef08c1ad`. Extract the text including examples from lines 61 through 787, dropping bracketed editorial notes.
3. [Gilbert and Sullivan](https://www.gutenberg.org/cache/epub/808/pg808.txt), `f3823966c933bf90a7460e06fbf5a81b24abf2edfa63e53b82b62c12cd66b3f1`. Start at 146, 2675, 5412, 7094, 9173, 11420, 13225, 16160, 18450, 20026, 21853, 22490, 25232, 28487 and stop before 31298. Use savoy plus start for the title except mikado at 9173.
4. [Poe volume one](https://www.gutenberg.org/cache/epub/2147/pg2147.txt), `c8d5fec040f1dc29be8d4e9cb7d3279b65bf894adea50544d99d400b2d587386`. Start at 1006, 3121, 4711, 5050, 6496, 8517, 9042, 9478 and stop before 9606. Use poe plus start except goldbug at 3121.
5. [Fourteen transcripts](validation.md) sorted by filename and titled with the stem. Finish with z340 and the first 390 characters of z408 from the [local solutions](../data/solutions). Transfer only the Z408 word lengths from the [archived segmentation](https://raw.githubusercontent.com/doranchak/zodiac-killer-ciphers/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/docs/letters/1969-07-31-cipher.txt), omitting the final 18. Five letter readings in that archive differ from the local strict key.
