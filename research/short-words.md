# Which Z13 texts do the movable units favor?

In the [primary test](short-words-plan.md), requiring both exact words somewhere in Z32 retains **0.1480%** of the word-model weight on Z13. Giving every short string equal weight retains **17.8516%**. The gap is a factor of about 121. This is a tension among three assumptions, namely ordinary complete words in the short answer, exact rotation in both ciphers and literally spelling out the units in the long answer. The comparison cannot tell which assumption to drop.

The same calculation without the unit words shows a much smaller effect. Moving from rotation in Z13 alone to rotation shared with Z32 keeps 99.77% of the word weight. The corresponding fraction of strings is 99.67%. Five shared signs by themselves tell us little about the short text.

## Population and method

| Domain | Distinct Z13 texts | Primary weight relative to previous row | Uniform fraction |
|---|---:|---:|---:|
| One value per sign, different signs may share a letter | 208,827,064,576 | 1 | 1 |
| Short rotation | 129,392,640,000 | 35.2763% | 61.9616% |
| Shared rotation | 128,970,316,800 | 99.7666% | 99.6736% |
| Shared rotation and both words | 23,023,311,208 | 0.1480% | 17.8516% |

Use the [two printed orders](../data/sources.md). The [placement theorem](covering.md) gives the exact meaning of both words. No Z32 reading gets a language score here. The short readings are weighted by the [word model](spacing.md), with ordinary words alone or an equal mixture of unchanged spelling and one uniformly placed substitution. The latter has 325 possible changes. Its relative weight is 325 times the literal sum plus the sum over all one-letter alternatives. Complete edges require whole tokens. Clipped edges can start or end mid-word. The writer vocabulary is a [mixture](vocabulary.md) of books, period English and seven 1969 letters. These are overlapping models built on the same books.

### Retention given shared rotations

| Vocabulary | Whole, literal | Whole, optional change | Clipped, literal | Clipped, optional change |
|---|---:|---:|---:|---:|
| [Books](results/short/book.tsv) | 0.0290% | 0.1288% | 0.2384% | 0.3150% |
| [Contemporary](results/short/contemporary.tsv) | 0.0317% | 0.1289% | 0.2519% | 0.3294% |
| [Writer](results/short/writer.tsv) | 0.0565% | 0.1480% | 0.1908% | 0.2727% |

[Relaxing the long words](short-tolerance.md) has a much larger effect than allowing a short spelling change. A real personal name, taunt or rearrangement can behave very differently from these word distributions. The [solved-window tests](vocabulary.md) show the value of spelling tolerance and the risk of interpreting a peak. In particular they reveal some letters in advance, while no letters of Z13 are supplied here.

## Exact optima within the model

The whole-word winner for shared cycles without the units is SOUTHTHEHOUSE under every vocabulary, with either spelling rule. This agrees with the [letter search](exhaustive.md) on one tempting phrase. Its H occupies all three circled signs. The isolation rule prevents H anywhere in Z32. With no transposition it needs [at least three unit changes](units.md).

When both units must be literal, the whole writer model with a substitution chooses UPONLILTLEOUT. Its strongest division starts from UPON LITTLE OUT. This reading takes 6.394% of the primary weight left in the union. The exact-spelling peaks are GROWTHTOTWOGO for books and contemporary English, and OFTIMEMRMOTOR for the writer mixture. They illustrate a failure of independent word probabilities to enforce grammar or the context of “My name is.”

The [follow-up comparison](short-optimum-plan.md) sums all divisions and all allowed spelling events per emitted string. In all 48 comparisons on the four overall domains, the strongest individual path also produces the highest-weight string. For the 119 placements scored separately, the winner changes in 31 book, 58 contemporary and 54 writer comparisons. All 1,476 optima were unique. These are results of the exhaustive programs. Lean proves the [pruning rule](../src/Zodiac/Bounds/Composition.lean). The three tables give [book](results/short/book-best.tsv), [contemporary](results/short/contemporary-best.tsv) and [writer](results/short/writer-best.tsv) ranks, with the original rescore as the floor.

## How a placement can look good for the wrong reason

In each vocabulary and mode, the greatest total short weight occurs at two tied placements, INCHES at 12 with RADIANS at 18 or 19. Each contains 77.01% of the union's primary weight. Those percentages overlap. Dividing by the number of compatible strings changes the ranking. RADIANS at 23 and INCHES at 4 gives a primary mean weight 2.548 times that across shared rotation. Of this placement's weight, 64.44% comes from SAYSTATUTEYSU, one letter from SAY STATUTE YOU. The same placement without spelling allowance falls to 0.343 times the mean.

One token explains much of the latter result. The literal writer model puts 96.01% of that placement on SAY STATE TEYSE. Both occurrences of TEYSE in the training books come from *A Concise Dictionary of Middle English* by Mayhew and Skeat, normalized book row 397 counting from zero. A high score here can reward an accidental dictionary entry. These rankings include a search over 119 placements.

## Checks and reproduction

The [C++ calculation](../src/short/search.cpp) fixes the values on A, N, 0 and M in 456,976 ways, then represents the four single signs by disjoint sets of letters. The 22,632,692 distinct rows shared among the domains each use 91 word spans. The [branch search](../src/short/marginal.cpp) partitions a row when its bound could still tie the floor. It retains every qualifying string. [Separate Python code](../src/short/audit.py) recomputes the counts from sign partitions, the eligibility of each reported winner, and the winning scores from raw token frequencies. For a shared reading it actually constructs a completion. It does not repeat the optimization. The tests compare optimization and rank counts to enumeration on small alphabets.

Use the [local input setup](methods.md) and [frequency table](vocabulary.md). The commands for the primary vocabulary are below. Omit the final writer argument for contemporary English. Omit the terms path too for books.

```sh
build/regions
build/short_words 0 456976 build/inputs build/outputs/spacing/terms.tsv writer
build/short_optimum research/results/short/writer.tsv build/inputs build/outputs/spacing/terms.tsv writer
python3 -m src.short.audit build/inputs build/outputs/spacing/terms.tsv research/results/short --optima research/results/short
python3 -m unittest discover -s tests/short
```
