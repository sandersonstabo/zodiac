# Matching portions of the two readings

The [shared cycle restriction](rotations.md) and the [exchange comparison](neighbor-plan.md) give different reasons for looking at adjacent letters. The first applies to a fixed cycle per letter. The second gives the short message one sign per letter and lets the long one depart from its cycles. Compare their consequences for shared portions of plaintext, allowing the signs in the two messages to differ. The exact strict result was obtained before this plan.

## Exact limits

Score an alignment by the equalities it requires. Group signs by the transitive closure of those equalities. For every resulting group separately minimize the number of breaks, then in a separate calculation the number of skipped signs as defined in the [earlier unit analysis](turns.md). Compare independent phases on a common cycle, independent cycles, and a short key with a different letter at each distinct sign and a cyclic long key. Check all windows including the printed spelling and three changes near the hook. Check that the group counts and actual orders used in a claimed witness can coexist. A lower bound may be zero for a reason unrelated to the historical key.

## Uncertain matches

Use the one-sign short model from the [link comparison](neighbor-links-plan.md) with unaltered Z32 and the three X orders from the [removal comparison](removal-plan.md). Also use the printed X with the three exchanges in Y already screened. Record the posterior distribution of the longest common substring of plaintext, and of the longest run starting at every pair of positions. Record the exact pattern of equality at six pairs of signs.

| Sign in X | Sign in Y | Why test it |
|---|---|---|
| N | k | Extends the shared three letters to the left after moving the hook by one in either message |
| N | L | Would make X cells 2–4 match Y cells 27–29 |
| A | C | Would extend that match one step earlier |
| Circled sign | P | Would extend it one step later |
| K | W | Would extend it another step |
| Circled sign | k | Extends the shared three letters if X uses order 312 |

For each model and inventory, give the joint and marginal frequencies of these equalities. Inspect the probability of two separated matches, and the distribution of the actual letters at the four-letter match. Use the printed order for all positions unless marked. Also report probabilities of repeated words involving OFTHE given the five aligned letters. The strong preference for this opening was known in advance.

Start with 128 independent groups of 65,536 paths in each model and check numerical error. Validate the extraction against direct enumeration on small inputs with planted and accidental matches. Check exact exclusions, equality of the inferred events when guaranteed by the alignment, consistency of the estimates between halves, and joint log likelihood against the earlier measurements. A run that is exceptional only for a particular ordering of signs selected from the same data needs new evidence.
