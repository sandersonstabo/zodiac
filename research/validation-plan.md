# Short-message validation plan

Recorded 2026-12-15 after the [reference audit](reading.md) and before running the ranking comparisons. This is a local plan. The known answers guided the overall experiment and the proposed normalizations. They must be hidden from the scoring functions.

## What spelling tolerance buys

Use every consecutive 13- and 32-character window in each solved message, with the known route supplied. Extract signs first. Test recognition of the literal answer and, separately, the proposed conventional wording. The latter can have one more or one fewer letter. No fragments of the unresolved Z408 ending.

For a reproducible recognition test, put each answer among 8,192 distinct English alternatives of each relevant length, without telling the scorer which it is. Sample from the reserved fifth of the Brown documents and exclude duplicates of the answer. Include the shorter and longer alternatives for methods allowing a gap. Also check how often a language search without the answer supplied contains the answer at all. Report ranks, failures and the number of compatible alternatives, counting ties. A recognition rank measures selection among offered answers and does not establish free recovery.

Use a character model with up to four preceding letters, trained on the other four fifths of Brown. For writer adaptation mix in the seven 1969 non-cipher texts and, separately, the other solved text. Never train on the tested message. Use a later unenciphered text sample as a harder comparison wherever enough material is available. Keep letter chronology visible.

1. Exact repeated-sign constraints.
2. Permit one, then two, inconsistent positions. Charge about six natural log units per position, corresponding to roughly one specific alternative in 500. This is a sensitivity setting.
3. Add one gap inside a total budget of two. Penalize it even when it can be hidden on a singleton.
4. Reduce the cost of changes within broad sound classes. Report separately from uniform errors.
5. Introduce writer language under the same edit settings. Compare against the same language with a strict key. Test recurrent spellings under a held-out cipher.
6. Check a separate alternative reading order using rules fixed independently of proposed names or phrases. Charge for additional opportunities by applying the same search to controls.

An isolated one-letter misspelling and the use of a wrong symbol can have identical observable consequences. No attempt will be made to infer which occurred from a mismatch alone.

## Adjusting for the unusual repeats

Use a second benchmark that assigns artificial signs to the same literal letters. Match Z13's one triple, three pairs and four singles or Z32's three pairs and 26 singles. Preserve letter order and accept only feasible windows. Randomize the available positions without inspecting the language score. Their locations must differ from those in Z13 if a true passage lacks the required equalities. Report selection effects.

Test paired passages within the same solved message, with disjoint spans and five common signs. Two shared signs appear twice on the short side, three once, all once on the long side. Evaluate whether seeing the other text helps select the true pair and how often an erroneous shared sign destroys that gain. This conditions on a common key and cannot establish one for 1970.

## Interpreting a result

Report the whole benchmark, including models that do badly. Overlapping windows are dependent. Frequencies are descriptive. A candidate with a high language score, especially one selected over many routes, still needs a prediction it was not built to match. Historical spellings and publications can suggest guesses but cannot identify anyone.
