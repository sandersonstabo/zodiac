# What changes with singular units?

With the two sign inventories imposed together, there is exactly one way to fit two complete terms connected by AND or PLUS. It is **ONE INCH AND A RADIAN** at positions 9 through 25 in Z32. The surviving phrase is an input to a test. It supplies 17 letters and leaves at least 1,127,579,760 complete text pairs. It provides very little evidence of authorship or intent.

Here X denotes Z13 and Y denotes Z32. The [plan](grammar-plan.md) uses both orders, any disjoint positions, 138 wordings per term, and 14 optional joining words. It includes the integers from zero through 100, articles, fractions, mixed numbers and decimals. A grammatical term ending INCH or RADIAN uses the singular. Each trial keeps the printed order of [both ciphers](../data/sources.md). All positions in this report start at one.

## What the joint model forces

The [Lean statements](../src/Zodiac/Grammar/Statements.lean) and [proofs](../src/Zodiac/Grammar/Classification.lean) establish the following for the [joint model](projection.md). A single assignment of letters to signs has to work with the Z408 and Z340 sign counts independently. Each inventory allows its own cyclic order. The short text has eight distinct values, with only the first instance of each sign used in the rotation test. All of Y participates. X begins with a copy of the five or six letters beginning at Y26. All of this is conditional on a reconstruction rule. The [comparison](alternatives.md) illustrates the effect of a different rule.

* Every feasible pair of terms with those spellings puts the distance first and starts INCH at Y12. In particular the C at Y14 is also at Y6 because the same sign occurs twice. The theorem requires no joining word.
* Only the ordinary singular and integer terms survive. The 22 placements with the observed sign counts include twelve with two singulars. AN INCH accounts for twelve placements, ONE INCH for eight and FOUR INCHES for two. Giving at least one sign to each letter adds six placements, including SIX INCHES.
* AND forces the two singular terms above. PLUS is impossible. The [one-edit experiment](grammar-edits.md) tests both conclusions under imperfect spelling.

The formal catalogue includes the placements and the additional requirements on intervening letters. Its zero-based positions differ by one from the tables. It covers the joint profile. Counts of full completions, individual profile searches and language results below use separate code.

## Which restrictions matter?

The first number in each cell counts placements, including adjacent terms and those with a free gap. The next two numbers count placements allowing AND and PLUS respectively. A free gap can also admit several specific joining words. A long spelling can incorporate a shorter one. These are overlapping possibilities. Rows [without](results/runs/grammar/wording-0-5-both.tsv) and [with](results/runs/grammar/wording-1-5-both.tsv) extra signs contain a witness and a count of complete pairs for every interpretation.

| Absent letters | Links | Z408 | Z340 | Minimum as period | Both periods |
|---|---:|---:|---:|---:|---:|
| Excluded | 5 | 1,466 / 13 / 21 | 440 / 10 / 8 | 506 / 3 / 9 | 22 / 1 / 0 |
| Excluded | 6 | 1,377 / 9 / 18 | 409 / 7 / 8 | 479 / 2 / 9 | 22 / 1 / 0 |
| One sign | 5 | 1,568 / 14 / 22 | 623 / 14 / 9 | 747 / 6 / 10 | 28 / 1 / 0 |
| One sign | 6 | 1,474 / 10 / 18 | 579 / 9 / 9 | 709 / 3 / 10 | 28 / 1 / 0 |

For example the five-link Z408 list allows 21 alternatives with PLUS. The joint result depends strongly on asking the very same reading to work for two different systems. No pair of terms occupied both ends of Y in any of the 16 searches.

## What do the remaining letters say?

I used the [word boundaries](breaks.md) of all supplied terms and required both texts to begin and end at a boundary. The [rankings](results/runs/grammar/pairs.tsv) give the first eight full pairs for books and Brown independently with maximum context four letters. Each includes a field `rest` concatenating the letters of Y outside the supplied text. These sections remain separate in scoring. Each winner was checked for membership in its specified class.

| Absent letters | Links | Cases with specific gaps included | Same best X | Same best Y | Complete pairs for AND |
|---|---:|---:|---:|---:|---:|
| Excluded | 5 | 38 | 13 | 8 | 34,979,101,200 |
| Excluded | 6 | 38 | 12 | 11 | 1,127,579,760 |
| One sign | 5 | 44 | 13 | 8 | 735,529,280,160 |
| One sign | 6 | 44 | 19 | 10 | 12,270,214,080 |

Five links with the observed counts put OURSEBENEFRON first in both models for AND. The remaining sections of Y are OOPTICOF and OURSETO for Brown, OOSPICOF and OURSETO for books. With six links both choose OFSPIRINITSON and the sections OOOSECUT and OFSPIRO. That agreement fails to supply a convincing continuation. The [projected counts](conjunction.md) quantify how many short answers are still possible.

## Reproduction

Prepare the [text inputs](methods.md) and build `emission_phrases` as in the [boundary experiment](breaks.md). The scorer optimizes separately inside each case.

```sh
for profile in both early late minimum
do
  for pad in 0 1
  do
    for width in 5 6
    do
      python3 -B src/runs/grammar.py data build/grammar "$pad-$width-$profile"
    done
  done
done
python3 -B src/runs/compose.py prepare data build/grammar
for pad in 0 1
do
  for corpus in books brown
  do
    build/emission_phrases build/inputs "build/grammar/terms-$pad.tsv" "$corpus" 5 edges 8 literal "build/grammar/breaks-$pad.tsv" >"build/grammar/pairs-$pad-$corpus-edges.tsv"
  done
done
python3 -B src/runs/compose.py report data build/grammar edges
```
