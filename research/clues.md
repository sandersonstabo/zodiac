# What the postscript predicts about both texts

The [July postscript](https://www.zodiackiller.com/LL5HR.html) describes the subject of Z32. It does not say the same words will appear in the plaintext. The following tests distinguish a known ending, movable words and whole phrases. No locations or physical interpretations enter the scoring.

## What movable words cannot decide

If each sign has a fixed letter with no other restriction, **every Z13 key extends to Z32 containing both unit words in either order**. The extension can depend on the chosen order and positions. For example, starting RADIANS at 1 and INCHES at 13 uses no Z13 sign. Starting INCHES at 1 and RADIANS at 15 also works. These starts are counted from one, with the two rows joined.

Of 210 nonoverlapping placements in each order, exactly 17 with RADIANS first and 21 with INCHES first work for every Z13 key. These also give the smallest possible numbers of placements for one key. A key that maps every Z13 sign to Z attains both bounds because neither word contains Z.

The [Lean proof](../src/Zodiac/Placement/Census.lean) uses the actual sequences. [Extension](../src/Zodiac/Placement/Extension.lean) shows that testing the constant Z key suffices. If it extends, the two words cannot have touched any old sign. Retaining any other old assignments and filling in just the new observations therefore works. The [statements](../src/Zodiac/Placement/Statements.lean) permit several signs to stand for a single letter. They impose no word breaks outside the anchors, no language requirement for the rest of Z32 and no order on the use of alternative signs. The [rotation test](repairs.md) adds a restriction on that order.

## A short deduction

Suppose the last six letters are **INCHES** in printed order. Then Z32 positions 27 and 29, signs E and the crosshair, represent I and C. If the same key also applies to Z13, its second and fourth letters have to be I and C. Of [4,833 different strings](historical-screen.md), 4,705 meet Z13's own pattern exactly. Just **three** survive this ending. None is in the filtered 67. This gives a necessary condition, not three identifications.

For the previously proposed [Alfred E. Neuman](https://www.history.com/articles/the-zodiac-ciphers-what-we-know) reading, the two positions are L and R. The sign N also has to cover both F and M. Those involve three different sign groups. Changing one letter cannot fix two of them. This lower bound of three changes applies even if every other letter of Z32 is free. Allowing one gap in the long side still gives no pair within two changes. With no prescribed ending, both words can occur in order with this short proposal for 17 placements at total cost one. The objection is specific to the ending and key assumption.

An ending of **RADIANS** would force Z32 to begin RS because signs 1 and 26 match, as do 2 and 32. It would also force A and I at the two Z13 positions. An ending of INCHES forces S as the second letter of Z32. The incompatibility of that S with an ordinary opening number word has been [discussed previously](https://forum.zodiackillerciphers.com/community/zodiac-cipher-mailings-discussion/z32-form-why-these-specific-constraints/).

| Exact requirement on Z32 | Z32 masks | Masks fitting Z32 | Distinct short strings fitting both | Pairs |
|---|---:|---:|---:|---:|
| Ends INCHES | 1 | 1 | 3 | 3 |
| Ends RADIANS | 1 | 1 | 36 | 36 |
| RADIANS earlier, ends INCHES | 20 | 18 | 3 | 30 |
| RADIANS before INCHES anywhere | 210 | 178 | 4,705 | 89,285 |

With the ending fixed, all 30 exact pairs place RADIANS at one of ten starts from 11 through 20. With both words movable, **every** exact short text survives. The first word can occupy positions 11–17 and the second 18–23. The two repeated O positions do not conflict since position 6 is free. Neither word then touches any shared sign. This explains the saturation without appealing to a dictionary. Unknown positions can take any value compatible with the other letters.

The postscript also admits a tempting 17 + 15 split. Expand the ampersand as AND and count the number mark as one free position, or write PLUS and omit that mark. Only the first repeated pair agrees in either version. The other two require S to equal A, and C to equal N. Neither literal arrangement yields a pair within two edits.

## Restricting the wording

[Phrase generator](../src/clues.hpp). Use the two units from the postscript with grammatical singular or plural endings. Quantities include zero through twelve, a one-digit decimal part, common half and quarter expressions, and articles. Join the two quantities directly or with AND, PLUS or BY. Fourteen openings include the empty string, short phrases, and the previously proposed ESTIMATE. This deliberately small vocabulary tests textual compatibility without deciding which quantities are plausible in the world. It is exploratory. Larger [prior grammar studies](https://github.com/winchxyz/zodiac-z13-z32/blob/283893b0f6ebf50c8e84f2fa9a45e3311d04c398/REPORT.md) already establish that the Z32 repeats alone permit many numerical statements.

Count distinct strings 31–33 letters long. Optimize over possible gaps, with the same [joint scoring rule](coupling.md) and 4,833 short strings. Columns headed one and two count exactly that minimum cost. A repeat mismatch costs one even if the resulting spelling would be unlikely. The bare row is a subset of the next row.

| Order | Long strings | Exact on Z32 | Exact pairs | One | Two |
|---|---:|---:|---:|---:|---:|
| Written order, no opening | 9,134 | 0 | 0 | 0 | 3 |
| Written order, all openings | 47,724 | 16 | 0 | 16 | 851 |
| Swapped units, all openings | 47,724 | 0 | 0 | 7 | 2,588 |

In the written order, all 16 exact long texts start with ESTIMATE and yield only five shared assignments. None satisfies perfect homophone cycling even on Z32 alone. Only six can be extended to any Z13 within two broken cycle transitions. Cycle breaks are different from edited letters. Across all 20 previously defined routes and both unit orders, there is no exact pair with the short bank. There are additional one-edit pairs under two non-direct orders.

## Where the one-edit pairs come from

In written order, eight 31-letter texts each fit two mechanical strings. The required gap in every case falls at Z32 position 29, **inside** INCHES. The short signatures in A E M hook crosshair order are ANDRL and ANDRB. The gap eliminates the one position where they differ. These short strings are absent from both the filtered list and the separate wiki pool. The reversed-unit grammar gives seven texts against a single short signature, with the gap at position 27. No one-edit pair comes from two independently exact readings. The [June scan](https://www.zodiackiller.com/PLHR.html) shows the crosshair in line between its neighbors. There is no visible cancellation. It appears darker than in the [April scan](https://www.zodiackiller.com/MyNameIsLetter.html), which comes from a different reproduction. Neither darkness nor a favorable fit establishes a null.

| Alternate placements, including actual | Cases | At least 16 pairs within one | At least 16 with a gap at the crosshair | At least two short signatures |
|---|---:|---:|---:|---:|
| Reassign A E M among capital singletons | 2,730 | 148 | 72 | 550 |
| Also fix E | 182 | 10 | 2 | 40 |
| Only move the crosshair among eligible singletons | 22 | 12 | 4 | 19 |
| Permute all five shared labels in place | 120 | 25 | 2 | 35 |

The crosshair and fixed-E counts were examined after noticing which signs mattered. Other wordings and placements offer many chances for such a pattern. The sixteen hits reduce to a single partial correspondence. Deleting the crosshair in both messages would require 12-letter short guesses. Only two entries in the combined bank have that length. Neither works within two further changes. That tiny sample says little about nulls in general.

## Verification

Run `build/clues build/inputs` with one of the final arguments `masks`, `exact` or `joint` for the [anchor](results/clues-masks.tsv), [strict](results/clues-exact.tsv) and [joint](results/clues-joint.tsv) tables. In the mask results, rows ending in gap compare all three long lengths and count each short string once at its minimum cost. In the strict table the first stage demands both sides fit their own repeats exactly. The two placement tails in that table count capital reassignments with the hook and crosshair fixed.

Run `build/placements build/inputs` for the [placement controls](results/placements.tsv). The diagnostic stream gives the unit order, omitted sign on both sides, number of available short and long forms and the counts at zero, one, two and higher cost. [The index](../src/placements.hpp) deduplicates outcomes when multiple gaps lead to the same pair. Its [tests](../tests/placements.cpp) compare with direct enumeration on synthetic planted pairs under changed labels. [Mask tests](../tests/clues.cpp) compare against a separate full two-string search, including gaps and unknown letters.
