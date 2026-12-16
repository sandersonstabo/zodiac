# One corrected sign gives a unique wording under strict rotations

There is exactly one allowed Z32 repair in [this experiment](copied-sign-plan.md). Removing the first O sign, at position 6, permits **THIRTY TWO RADIANS AND A QUARTER INCH**. The corresponding Z13 has 2,662 readings. There is no convincing language support from Z13. A number well over a full turn is also a poor fit to the ordinary reading of the unit. This is a conditional result about the code, with no evidence that the writer meant to omit that sign.

## The theorem

Use [these raw signs](../data/sources.md) in printed order. The characters are sign identifiers. In particular, O denotes a glyph, and changing it says nothing about the plaintext letter O.

```text
X           AENz0K0M0[NAM
Y printed   C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9
Y repaired  C9J|#k[AMf8?ORTGX6FDVj%HCELzPW9
Y reading   THIRTYTWORADIANSANDAQUARTERINCH
X forced    WE?I???O?T?WO
```

X is unchanged. Permit no change or one deletion, insertion, replacement or adjacent transposition of the **signs** in Y. Decode both with a common deterministic key. Each letter has a cyclic order of distinct signs, with arbitrary starting places for each message. Require the full Y plaintext to be in the [two-term grammar](whole-terms.md), either order with AND or PLUS. All words in this test are literal. Allow every possible key and every period length. These assumptions are strong, particularly in light of [the solved-cipher controls](period-controls.md).

The [Lean statements](../src/Zodiac/Copied/Statements.lean) separate necessity from existence. [Necessity](../src/Zodiac/Copied/Necessary.lean) quantifies over arbitrary replacement signs, even outside the printed alphabet. [Existence](../src/Zodiac/Copied/Classification.lean) works even with eight different letters on X.

1. A single sign edit projects to at most one plaintext edit under the key. The [whole-message exclusions](whole-terms.md) constrain where it could have occurred. Inserting a sign, swapping two and doing nothing all fail at this stage.
2. Retain just two signs for one letter. They must alternate. If the same sign appears twice without the other one between, they cannot share that letter. For example, X8 and X13 are both M. A sign in Y that cannot occur inside this gap cannot share M's value. The analogous test for O still applies when its own pair remains intact.
3. The [Lean screen](../src/Zodiac/Copied/Screen.lean) uses the intervals in X for M and A and in Y for O. The [proof](../src/Zodiac/Copied/Impossible.lean) checks which signs survive the edit. It leaves only the deletion shown above. For sufficiency, one can assign the three private signs N, 0 and K the letters B, G and J respectively. Read each cycle in first-occurrence order in repaired Y followed by X.

## What X can say

Write `n, u, p` for the values of N, the circled sign 0 and K. The [exact condition](../src/Zodiac/Copied/Choices.lean) reduces X to `W E n I u p u O u T n W O`.

* Choose u from `BFGJKLMPVXZ`, the eleven unused letters.
* Choose n from those letters and O, excluding u.
* Choose p from the alphabet except H, O, T and u.

There are 11 × 11 × 22 = 2,662 strings. For eight different values discard O for n and also E, I, W and n for p. There are 11 × 10 × 18 = 1,980. [Lean proves](../src/Zodiac/Copied/Counts.lean) both lengths for duplicate-free lists, with a proof of membership in both directions. As additional links, N matching L and 0 matching P would require R and N respectively, both impossible. K matching W requires C, which works 121 times, including 110 with eight distinct values.

## Separate enumeration

The [independent search](../src/runs/copied.py) treats all unseen signs outside the two original alphabets as one interchangeable new symbol, `~`. It also tries every old sign including the three private to X. Each table cell counts repairs, with distinct source texts in parentheses.

| Change from the printed Y | Deterministic Y | Y rotates | X and Y rotate | Eight X letters as well |
| --- | ---: | ---: | ---: | ---: |
| Delete | 90 (84) | 10 (5) | 1 (1) | 1 (1) |
| Replace | 155 (14) | 69 (10) | 0 | 0 |
| Other or unchanged | 0 | 0 | 0 | 0 |

[The repair table](results/runs/copied/repairs.tsv) lists all 245, including letters with inconsistent rotations. [The completions](results/runs/copied/pairs.tsv) give every X string for the surviving repair.

## Language check

The [vocabulary](results/runs/copied/vocabulary.tsv) contains 599 types in the early letters and 31,010 in the broader English sample. The [scores](results/runs/copied/grades.tsv) are optimal segmentations with at most one spelling edit over X. A 2 in an edits column means the permitted search failed. No string works verbatim, even with the pooled lexicon.

| Vocabulary | One edit | One edit and at most one word of one or two letters |
| --- | ---: | ---: |
| Early letters | 0 | 0 |
| English | 127 | 9 |
| Pooled | 128 | 9 |

All nine limited matches remove X11 to leave TWO at the end. This follows easily from the forced suffix `T n W O`. Examples include WE LIPS POP TWO and WE LIMP MOM TWO. Repetition of a word in the proposed Y reading offers little support here.

## How common is a unique repair?

Keep each repair and the printed doubletons, varying only the [placement of the five shared signs](whole-positions.md). The placement refers to the printed Y **before** repair. Replacements may introduce an X sign or duplicate another Y sign. The [implementation](../src/attestation/repairs.hpp) therefore follows all thirteen X positions. It gives each unbound X sign a spare letter and checks the forced cyclic order for the others. A common rotation stays valid on removing private signs, which makes this sufficient for existence. [Direct graph tests](../tests/attestation/repairs.cpp) check the bit operations on independently generated examples.

| Comparison | Total | Any repair | One repair | One wording | This deletion and wording |
| --- | ---: | ---: | ---: | ---: | ---: |
| All | 7,893,600 | 2,666,778 | 616,777 | 1,161,541 | 637,437 |
| All with eight X letters | 7,893,600 | 1,922,640 | 533,688 | 910,116 | 527,520 |
| Same five slots | 120 | 68 | 18 | 18 | 36 |
| Capital slots | 2,730 | 983 | 215 | 419 | 360 |
| Preserve both spacings too | 7 | 4 | 1 | 3 | 1 |

The last column includes layouts with other solutions. The [distributions](results/runs/copied/positions.tsv) and [per-repair counts](results/runs/copied/carriers.tsv) separate repairs from wordings. These controls vary sign placement only. They condition on this grammar, all three original repeated pairs and the selection of the comparison groups. No discovery probability follows. Removing O was considered before the full enumeration, after the previous experiment, so it is an exploratory change.

## Reproduction

Use the [training inputs](attestation.md). From the project root run

```sh
python3 -B src/runs/copied.py data research/results/runs/copied
cmake --build build --target attestation_grade attestation_repairs test_attested_repairs
OMP_NUM_THREADS=5 nice -n 12 build/attestation_grade build/inputs build/outputs/spacing/terms.tsv research/results/runs/copied/pairs.tsv research/results/runs/copied
nice -n 12 build/attestation_repairs research/results/runs/copied/repairs.tsv research/results/runs/copied
PYTHONPATH=src/runs python3 -B -m unittest discover -s tests/runs -p test_copied.py
ctest --test-dir build -R '^attestation_repairs$' --output-on-failure
lake build Zodiac.Copied.Counts
```
