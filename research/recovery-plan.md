# Can a second fragment improve letter recovery?

The [window control](shape.md) establishes that the number of signs can often distinguish encodings even when the plaintext stays hidden. Predicting actual letters requires a separate check.

## Design

For all 55 literal fragments of the solved messages with exactly the Z13 letter multiplicities, encode each distinct plaintext letter in the short fragment X with the **first actual sign for that letter within that fragment**. Retain spelling errors, repetitions and the literal reading order. Leave a nonoverlapping 32-cell fragment Y of the same solved message unchanged. Require five shared signs. All 55 short fragments have at least nine possible partners.

Rank the eligible partners in five tiers. First use the exact Z32 multiplicities, all five shared signs single in Y, and three singles plus two doubles among the five in X. The next tier keeps the exact Y multiplicities and five singletons there. The third keeps those singletons and the counts on the X side. The fourth keeps the singletons alone. The last permits any other case with exactly five shared signs. Select the middle start in ascending order within the best available tier, using the earlier of two central choices. Also evaluate all exact matches. The prescreen finds 30 exact pairs from six Z408 starts and two pairs from one Z340 start. The effective number of independent examples is very small.

For each pair test the original shared-label mapping and four wrong versions. Rotate the names of the five common signs on Y by one through four places, in order of first appearance in X. Every incorrect control retains all internal repeats and the same shared sign set. Every displaced sign now points to an incorrect letter in the true X reading because the five letters in X are distinct. This control measures whether the link locations help. Tiers and the 55 targets were chosen by multiplicity before scoring.

## Evaluation

Use each other cipher's full wheel sizes and noise in reading order as the primary comparison. Repeat using each cipher's own capacities as a sensitivity check. The former can disallow the true joint text if a letter needs more homophones than that inventory contains. Report this support condition separately from empirical scores. In both tests, X obeys the one-sign rule. Use identical reset language priors as for the target, Brown and books, spans 3 and 5.

Read X first, then Y. In each run take independent groups of particles. Sum the predicted probabilities for each of the eight distinct X signs over groups using unnormalized pattern evidence as weight. Divide the groups into halves. If the two posterior vectors are u and v and the true letter is t, use the cross product 1 − u[t] − v[t] + Σ u[i]v[i] as the main score. Lower is better. It removes the positive squared sampling variation term if the halves are independent and identically distributed. Also report top-letter accuracy, weight on the true letter and consistency of the halves. Compare the original pair to X alone and to the average of the four wrong pairs. Score the five linked signs and the other three separately. Rank the genuine Y labeling among the five by joint probability.

Average over short starts, weighting each start equally even in the exact subset. For the latter average over all eligible partners within a start first. Report the number of starts, spread of results and the strongest disagreements. The short fragments overlap, the selection itself depends on true counts, training can share language with both ciphers, and no comparison tests the writer's actual intent.
