# Which letter does a shared key put under pressure?

Under the [planned test](short-sites-plan.md) nearly all the extra Z13 word weight from allowing one change in the two long words depends on **the E in INCHES**. Among newly admitted readings, **95.27%** of the whole writer model's weight can be rescued at that position alone. Among distinct readings counted equally the figure is **18.85%**. Dropping a letter gives similar shares, **95.82%** and **19.28%**. The difference between the two ways of weighting the same set is important.

This conclusion is conditional. It assumes the printed signs, one shared key, exact cycling with independent starts, two movable forward words and a word model for the short answer. The [postscript](https://www.zodiackiller.com/LL5HR.html) gives a topic. It does not establish that both unit words appear in Z32, nor is a missing E attested there.

## A rule proved in Lean

Hold a short reading fixed. Suppose both unit words cannot fit literally, but there is exactly one site at which a particular type of change lets them fit. Any placement in either order is allowed. Does the original letter at that site **have to occur on A, N, the circle or M in Z13**?

| Word | Operation | Always forced onto a repeated sign | Can instead be absent from all four |
|---|---|---|---|
| RADIANS | Replace | R₁ D₃ I₄ N₆ S₇ | A₂ A₅ |
| INCHES | Replace | H₄ E₅ S₆ | I₁ N₂ C₃ |
| RADIANS | Omit | R₁ A₅ N₆ | A₂ D₃ I₄ S₇ |
| INCHES | Omit | E₅ S₆ | I₁ N₂ C₃ H₄ |

Each number is the position in that word, starting at one. The two A's in RADIANS behave differently under deletion. So do the two S's across the words. [The formal classification](../src/Zodiac/Sites/Classification.lean) is an if-and-only-if statement over all compatible uppercase keys. The code numbers the concatenated sites 0–12. The [statements](../src/Zodiac/Sites/Questions.lean) are separate from the certificate tables.

* The [geometry proof](../src/Zodiac/Sites/Geometry.lean) shows that all 420 placements for replacements and 462 for deletions occur once. A replacement leaves its slot subject to the full cipher rules.
* For forced sites, suppose none of the repeated signs has the missing value. A successful placement then gives either an exact fit or a fit at a different site. The [transfer proof](../src/Zodiac/Sites/Transfer.lean) checks that switching placements preserves every sign group that the old constraints permitted. Other cases use the [interior argument](../src/Zodiac/Sites/Escape.lean) or a forced shared sign. The kernel checks all the [replacement](../src/Zodiac/Sites/Replace.lean) and [deletion](../src/Zodiac/Sites/Omit.lean) choices. The [E case](../src/Zodiac/Sites/Check.lean) has a shorter separate proof.
* There is at least one reading requiring each of the 26 individual repairs. For every site in the right column there is a counterexample to a repeated value. The [examples](../src/Zodiac/Sites/Examples.lean) use artificial letters for most readings. The [witness proof](../src/Zodiac/Sites/Witness.lean) supplies a full extension and rules out every competing site. In particular ON THE DEFEAT OF requires the E site under **both** definitions.

## Weight and counts

All four tests allow arbitrary placements of the remaining letters of Z32. For each operation count each Z13 text once if at least one site works. The new column removes any text compatible with both exact words. The primary weight uses whole words and one optional short substitution.

| Long operation | Distinct readings | New readings | Weight among all common cycles | New weight |
|---|---:|---:|---:|---:|
| Neither word changed | 23,023,311,208 | — | 0.1480% | — |
| One position free | 54,298,792,541 | 31,275,481,333 | 12.4640% | 12.3160% |
| One letter omitted | 54,056,375,388 | 31,033,064,180 | 12.3350% | 12.1870% |
| One position inserted inside a word | 25,198,085,202 | 2,174,773,994 | 0.1866% | 0.0386% |
| Neighboring letters swapped | 23,364,298,976 | 340,987,768 | 0.1667% | 0.0187% |

Of the weight for which the E site alone permits a substitution, 84.13% assigns E to the circle. Another 7.95% assigns E to N and M together and 6.44% to N alone. Counting equally, the circle accounts for 27.60%. The [isolation result](short-limits.md) is enough to force the E site whenever the circle has that value. Changing another letter would leave an E that cannot occur on any long sign. The circle does not explain the entire effect.

Across the three vocabularies, two boundary conditions and two short spelling channels, E alone accounts for 90.52–96.52% of the new substitution weight and 90.84–96.71% of the new deletion weight. These settings share data and assumptions. A [letter-frequency comparison](short-frequency-plan.md) tests whether ordinary repetition can explain the preference.

## Reproduction

The [C++ search](../src/short/sites.hpp) records 49 yes-or-no outcomes per reading. It splits the short domains until every member has the same outcomes. There are 434 different sets of outcomes. Distinguishing which repeated signs carry E gives 580 classes. The [separate Python calculation](../src/short/sites.py) enumerates 6,445 coherent placements across those variants, assigns letters to partitions of the short signs, and counts the unused letters by falling factorials. It recovers every class size. For each vocabulary and mode it checks all row memberships, positive path scores, summed scores for the displayed texts, class totals against the published aggregation, maxima across classes, and the previous cost-zero and cost-one totals. The [direct solver comparison](../tests/short/sites.cpp) checks 110 short texts against all 49 variants.

In the [counts](results/short/sites.tsv) and the [book](results/short/book-sites.tsv), [contemporary](results/short/contemporary-sites.tsv) and [writer](results/short/writer-sites.tsv) results, `any` allows a site, `new` additionally excludes the strict case and `only` requires that site to be the sole option within the operation. Missing rows have zero readings. The `sites` rows use a count of feasible sites. A `class` row uses an integer bit set, with bit 0 for exact, bits 1–13 for replacement, 14–26 for deletion, 27–37 for insertion after a letter and 38–48 for swaps. Within each operation index RADIANS first, then INCHES. The last letter of each word has no internal site to its right. The `e_signs` field uses 0 for the circle and a dash for none. The `path` field is the unscaled count of the best word division. To compare paths in the spelling channel, multiply a literal path by 325. The `chosen` field sums divisions of the displayed text. This step does not optimize the summed score over all competing texts.

```sh
build/short_sites
build/short_sites build/inputs
build/short_sites build/inputs build/outputs/spacing/terms.tsv
build/short_sites build/inputs build/outputs/spacing/terms.tsv writer
python3 -m src.short.sites research/results/short --inputs build/inputs --terms build/outputs/spacing/terms.tsv
```
