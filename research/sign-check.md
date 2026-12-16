# Which proposed spelling changes improve the sign order?

Using a 13-letter neighborhood to suggest changes and the known Z408 sign cycles to check them leaves **five suggestions, all five on the working list**. This holds in each [vocabulary](vocabulary.md). The planned 32-letter comparison works less well. Its strict version keeps one unlisted change and misses both instances of MOAT. The signs alone favor changing almost half the first 272 letters somewhere, so neither part of this check is reliable by itself.

## Independent changes to the first 272 positions

Start with the literal Z408 reading and key. At one site at a time erase the written sign but retain a slot in the sequence for its letter. Compute the minimum number of disagreements at all other sites over all cycle orders. Then move the erased slot to the sequence of the suggested replacement, keeping the timeline fixed. The same minimization must give a strictly lower count. This comparison never gets free credit for erasing a sign. The [earlier comparison](lapses.md) instead allows several changes together.

Of 272 positions, 133 have some letter that improves the cost, and 96 have a unique best letter that improves it. Eight of the 272 have a listed proposal. Five of those eight proposals improve the cost. The following table covers all eight and an extra site chosen by the strict test. The new cost is for the letter in the second column, which at 229 differs from the top word suggestion.

| Position | Letter change | Original slot | Changed slot | Strict 13 | Strict 32 |
|---:|---|---:|---:|---|---|
| 98 | A → S | 49 | 48 | Yes | No |
| 108 | E → S | 49 | 36 | Yes | Yes |
| 111 | A → I | 49 | 61 | No | No |
| 147 | A → S | 50 | 49 | Yes | No |
| 229 | A → S | 50 | 50 | No | No |
| 233 | E → T | 49 | 43 | Yes | Yes |
| 263 | C → S | 50 | 50 | No | No |
| 265 | S → A | 49 | 48 | Yes | Yes |
| 266 | N → A | 50 | 49 | No | Yes |

Correcting ANAMAL to ANIMAL makes the other signs fit worse by twelve. PARADICE is a tie. A small advantage of one deviation, as at 266, is vulnerable to changing the interval over which the order is fitted.

## How often do the two tests agree?

The [plan](sign-check-plan.md) fixes a primary comparison requiring a unique best *different* letter under the book score and an improvement in cycle cost over the original slot. The stricter variant also requires the replacement to beat the unaltered text after paying the spelling charge. A match requires the exact listed letter. The denominator is every suggestion passing the stated filter.

| Solved text | Window | Matches among proposals passing both tests | Strict matches |
|---|---:|---:|---:|
| First 272 of Z408 | 32 | 5/50 | 3/4 |
| First 272 of Z408 | 13 | 5/51 | 5/5 |
| First 390 of Z408 | 32 | 4/108 | 3/4 |
| First 390 of Z408 | 13 | 4/109 | 4/4 |
| Z340 in reading order | 32 | 3/156 | 3/10 |
| Z340 in reading order | 13 | 3/161 | 3/12 |

The 32-letter primary test keeps 45 unlisted sites. Strict filtering is doing considerable work. Across the three vocabularies, the strict suggestions on the first 272 are identical at each width *after* applying the sign check. Z340 is a serious limitation. Even with the solved key, most of its surviving changes are unlisted. A suggested letter with no sign in the fixed key is unavailable. The conventional list is a comparison set with uncertain labels, and the repeated MOAT examples are related. This is a test on solved keys and reading orders, with no warrant to treat these success rates as accuracies on Z13 or Z32.

## What Lean checks

[Selection](../src/Zodiac/Blind/Statements.lean) fixes four input lists of suggestions. There are 12, 11 and 12 at width 13, and a common list of nine at width 32. The [proof](../src/Zodiac/Blind/Selection.lean) checks the exact surviving sets above for the first 272. [Optimality](../src/Zodiac/Blind/Optimal.lean) bounds every permutation using penalties on assigned signs and verifies attaining orders. The proof takes the input lists as data. It does not prove their language scores or the accuracy of historical transcriptions.

Run `build/deviations` for the [complete cost table](results/spacing/deviations.tsv). A dash marks an unavailable letter. The column named by the literal letter is the erased-slot baseline. The column named baseline is the cost without erasing anything. Join by source and one-based site to the [book](results/spacing/sites.tsv), [contemporary](results/spacing/contemporary/sites.tsv) or [writer](results/spacing/writer/sites.tsv) table at the requested width. Require ties equal to one and compare the column named by best with the literal column. The strict rule also requires favored equal to one. The lists were checked independently against these outputs, and the affected groups in Z408 were also enumerated directly.
