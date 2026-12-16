# Testing letter keys against the keyboard

The [earlier observation](https://zodiackillerciphers.com/wiki/index.php?title=Encyclopedia_of_observations) about Z408 keyboard neighbors has a check available in Z340. The effect does not repeat. I would give a keyboard rule no weight in decoding either shorter text.

Use the [test choices](keyboard-plan.md) and the two [historical keys](../data/sources.md). Count each distinct sign exactly once. Test capital identifiers alone, and then include b c d e f j k l p q r t y where present as reflected or inverted letters. See the [transcription alphabet](https://zodiackillerciphers.com/wiki/index.php?title=Comparison_of_cipher_alphabets) and the [font in the key visualizer](https://doranchak.github.io/zodiac-cipher-key-visualizer/). The lowercase z is the crosshair. The letter I and the vertical bar are distinct identifiers. This operational definition may differ from other visual tallies.

| Key | Eligible signs | Matches | Expected, all shuffled | Upper tail | Expected, eligible shuffled | Upper tail |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Z408, with variants | 36 | 10 | 6.26 | 0.0798 | 6.31 | 0.0826 |
| Z340, with variants | 35 | 5 | 5.79 | 0.7127 | 5.89 | 0.7277 |
| Z408, capitals | 25 | 6 | 4.20 | 0.2326 | 4.36 | 0.2608 |
| Z340, capitals | 24 | 4 | 3.97 | 0.5797 | 4.25 | 0.6404 |

The tails include ties. Z408's 10 pairs, printed sign first, are AW, WE, SA, cV, fD, VB, tR, YU, UI and kI. Z340 gives SD, ER, TR, GT and kI. This measures assignment proximity. It says nothing about what equipment the writer used. Separate checks for neighboring letters in the alphabet, wrapping or stopping at the ends, give one match per key. Each key gives two self-maps with variants. None of the 16 upper tails per key survives correction for the family. See [all results](results/runs/keyboard/summary.tsv).

## Counting without simulating shuffled keys

Make a square board with a row per sign and a column per labeled assignment. The E columns have the same letter but distinct labels. A square is marked if that pairing counts as a hit. In the unrestricted comparison, the rows of ineligible signs have no marks.

Write R(j) for the number of ways to place j rooks on marked squares, no two in a row or column. With n columns, a placement extends to (n−j)! permutations. Conversely, a permutation with h hits contributes exactly choose(h,j) ways to select marked squares. Thus, if H(h) denotes the number of permutations with h hits,

```text
R(j) (n−j)! = sum over h ≥ j of choose(h,j) H(h)
```

Determine H from the largest h downward. The [implementation](../src/runs/keyboard.py) visits the rows in physical order across the keyboard. It keeps track of the number of slots used for each nearby letter. Once no future row can use that letter, forget its count. Store the [integer table](results/runs/keyboard/distribution.tsv) of placements, products and exact permutation counts. I repeated the computation in reverse row order and checked the inverse binomial sum and forward equality for all 992 rows. [Tests](../tests/runs/test_keyboard.py) also compare with enumeration on small alphabets with duplicate slots.

## A separate Lean check

[Draws](../src/Zodiac/Keyboard/Draws.lean) establishes coverage of all permutations with no duplication of distinct slots. [Matching](../src/Zodiac/Keyboard/Matching.lean) and [Recovery](../src/Zodiac/Keyboard/Recovery.lean) prove the identity and the downward step. The exact large histograms use Python integer arithmetic. Lean verifies a separate conclusion starting from the actual historical key tables.

[Historical](../src/Zodiac/Keyboard/Historical.lean) computes the observed keyboard counts and R(1) directly from both keys. In Z340 there are 365 marked squares when shuffling 63 slots or 206 when shuffling 35. In either case **strictly more than a third of permutations reach the observed five hits**. To see why, use 2 R(2) ≤ R(1)². For every nonnegative integer h the [bound](../src/Zodiac/Keyboard/Bound.lean) checks

```text
18 h ≤ 2 choose(h,2) + 60 + 30 × indicator(h ≥ 5).
```

Sum over permutations and substitute the first two identities. The conclusion needs neither the optimized program nor its stored outputs. It rules out an unusually high count at the conventional 5% level on the second key, under either specified shuffle.

```sh
time nice -n 12 python3 -B src/runs/keyboard.py data/solutions research/results/runs/keyboard
PYTHONPATH=src/runs python3 -B -m unittest discover -s tests/runs -p test_keyboard.py
lake build Zodiac.Keyboard.Historical
```
