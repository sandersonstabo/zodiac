# Can a model find the proposed spelling corrections on its own?

**It located 16 of 20 listed substitutions in the most suspicious tenth of positions. For 12 of those 16, the most likely different letter agreed with the proposed correction.** The [comparison plan](corrections-plan.md) used a fixed 32-letter window at every position. Ranking first among possible changes does not mean the model preferred any change to leaving the text alone.

The generator sees literal text. A separate [evaluation](../src/spacing/assessment.py) reads the [editing proposals](../data/solutions/edits.tsv) after generation. They are uncertain interpretations. This test does not establish what the writer intended. In particular, repeated forms could reflect preference, deception or habit. A code assignment or a transcription can also produce an apparent misspelling.

## Reading the numbers

The [word model](spacing.md) sums over all ways to insert spaces. It gives equal prior probability to no change and to exactly one substituted letter. Each of the 25n possible substitutions in a window of length n gets a prior of 1/(50n). To compare a particular revised string with the original, divide its language weight by the original weight times 25n. An odds ratio above one favors that change. To rank a site, add the probabilities for all 25 changes at that position, normalized over all edits in that window and no change. Every site has one predetermined context. Those probabilities across different sites need not sum to one.

The [program](../src/spacing/changes.hpp) splits an edited string into the part before the affected word, that segment, and everything after it. For every window the sum of all the single-change scores equaled the one-mismatch count from a separate recurrence. The generator considered 25 alternatives for each of 30,831 window positions, including 14 proposals, using exact integer weights.

| Window and source | Listed sites | In top tenth | Best replacement agrees | Both | Changes favored over original | Of these, agree |
|---|---:|---:|---:|---:|---:|---:|
| 32, Z408 | 9 | 7 | 8 | 6 | 10 | 6 |
| 32, Z340 | 11 | 9 | 7 | 6 | 12 | 4 |
| 13, Z408 | 9 | 7 | 8 | 7 | 13 | 8 |
| 13, Z340 | 11 | 9 | 7 | 7 | 18 | 7 |

The [site results](results/spacing/sites.tsv) count ties conservatively. The top tenth contains 39 positions for Z408 and 34 for Z340. Counts exclude additions or deletions from the positives and count two replacement letters in one word separately. Rankings can differ for adjacent positions because the windows move with the site.

## Specific examples from the book model

- At Z340 site 123, the U in BECAUSE beats the literal A of BECAASE by a factor of about 13 even after the substitution charge.
- At the two Z340 occurrences of PARADICE, the C-to-S proposal ranks first among alternatives but gets about 0.65 times the unchanged weight. At the Z408 occurrence, the same odds are about 7.1. Z340 site 145 favors changing L to I in PARADLCE by over a million to one. At the next letter the model picks I again, leaving S in 14th place. Two simultaneous edits are outside this model.
- Z408 site 111 favors correcting ANAMAL to ANIMAL by more than 200 to one. The [sign check](sign-check.md) gives a strong reason to preserve the printed letter when explaining the encryption.
- The model favors changes at Z340 positions 59, 60 and 61 around TV SHOW. Its training books contain no standalone TV token. The [vocabulary control](vocabulary.md) tests that omission.
- At Z408 site 98, S ranks first among replacements for the A in MOAT, but the site itself ranks 197 of 390. The corresponding site 147 ranks eighth. The best proposed letter is not a reliable guide to where a substitution occurred.

Twelve favored changes in the longer contexts fail to match the working list. Nine are within three letters of a listed change, including one alternative correction at the same position. The other three are the TV group. This clustering was observed after ranking.

## Choosing one change for a whole window

The second measurement asks for the single strongest replacement anywhere in each window. The [window records](results/spacing/windows.tsv) also include proposal labels from the [historical screen](historical-screen.md).

| Window and source | Tests | Best edit agrees | Favored over original | Favored and agrees |
|---|---:|---:|---:|---:|
| 32, Z408 | 359 | 165 | 126 | 123 |
| 32, Z340 | 309 | 128 | 138 | 87 |
| 13, Z408 | 378 | 72 | 74 | 68 |
| 13, Z340 | 328 | 55 | 101 | 53 |

The same apparent error can win in many overlapping windows, so the 123 matches do not represent 123 independent errors. In the proposal comparison, one spelling change beats leaving the text alone for five of nine 13-character entries and one of five 32-character entries. These are entry counts, including duplicates. The 12-character proposal is excluded. Proper names and deliberate spellings need not resemble book words. No reading is validated by improving its spelling.

## Reproduction

With the [spacing inputs](spacing.md#reproduction) prepared, use the following commands. The large intermediate file stays local in the build folder.

```bash
d=build/outputs/spacing
cmake --build build --target corrections
python -m src.spacing.passages build/inputs | build/corrections build/inputs > "$d/revisions.tsv"
python -m src.spacing.assessment build/inputs "$d/revisions.tsv" "$d"
```
