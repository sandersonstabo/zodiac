# Separating the two groups of shared signs in the repair class

The [joint repair test](repairs-plan.md) gives high weight to more than one candidate with the letters RAN at positions 8–10 of Z32. Test how much the adjacent letters, the later two letters and the three absent signs contribute separately. This is a follow-up on a selected class.

The baseline is the prior over the 15,960 candidate Z13 readings. Relative to that baseline, keep the complete internal Z32 equality pattern and observe one of the following.

| Run | Matches | Required absences |
|---|---|---|
| Early | 8, 9, 10 | None |
| Late | 27, 29 | None |
| Both | All five | None |
| Full | All five | M, O, T as plaintext values for the three nonshared Z13 signs |

The labels outside each selected set are unobserved. In particular, they can coincide even when that would be forbidden in Full. This gives a valid marginal for each set. A match with a specified slot contributes 1/m where m is the number of slots for the relevant plaintext letter. For k matches and no required absences multiply by the falling factorial (M)ₖ for total inventory M. The full observation uses the original multiplier (M)₈/(M−29)₃. The change with each observation can be recorded as the ratio of the new to old probability of a single reading or of a whole group. No independence between the two groups of cells is assumed.

Run the three new cases with the six language variants and five sign settings. For the early and late runs collapse candidates that agree on the tested positions. Their relative weights within a group must stay at their prior values. Restore those weights before ranking. Use fresh samples for each run. Record the top readings before and after conditioning, the total mass on RAN, and the differences for the first two joint leaders AIMGOTONORMAN and ALMYOTONORMAN. Check the late gap character distribution under these alternatives. Check the change from Both to Full against a terminal probability correction from the same particles. Here M, O and T are distinct and none occurs on the five shared signs. Given Y, the correction is (M−5)₃/(M−29)₃ times the product of (m−r)/m for those three letters with r slots occupied in Y.
