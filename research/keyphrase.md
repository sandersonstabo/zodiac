# Do Poe’s two 26-letter keys predict Z13?

The [July 1841 text](https://www.eapoe.org/works/essays/fwsw0741.htm) gives the English and Latin keys for two submissions. The [test plan](keyphrase-plan.md) explains the historical connection, why the original method cannot generate all of Z32 and what reversing the mapping would predict.

| Key over the 26 singleton signs | Forced Z13 pattern | Best possible distance in 4,833 guesses | Main rank among 2,730 |
|---|---|---:|---:|
| A WORD TO THE WISE IS SUFFICIENT | `TC.E...O.D.TO` | 2 | 2,183–2,184 |
| SUAVITER IN MODO FORTITER IN RE | `TR.N...E.I.TE` | 2 | 46–63 |
| A through Z in order | `FV.X...G.E.FG` | ≥4 | 1,732 |

A dot is filled by one of the three private signs, respecting their repeats. For each key, the language test sums all 17,576 completions. The distance test counts individual letter differences from the best completion, charging one for a required addition or deletion on guesses of length 12 or 14. Five guesses per phrase are two edits away. All ten belong to clusters of generated forms.

The Latin key looks better until we inspect what the model rewards. Eighteen placements produce the same five predicted values. One completion, `TRANDIDEDIATE`, contributes 69.1% of the sum with two letters of context. This continues to happen when the general corpus is replaced with books. At one letter of context the Brown rank is 792–809 and at four it is 123–140. Leaving the priors on the five predicted values in the score improves the main rank to 7–24. Neither the near matches nor the highest weight completion supplies a convincing phrase. These data do not rule out all spelling variations or all uses of Poe.

The [table](results/keyphrase.tsv) includes both corpora, both scores, the mass share of the strongest completion and tie ranges. Run `build/keyphrase build/inputs brown` and repeat with `books`. Filter for `[zAEM` in the labels column and compare with all the rows of the same sample, span and key. The [tests](../tests/keyphrase.cpp) compare the three-letter enumeration to elimination for every assignment over a small alphabet.
