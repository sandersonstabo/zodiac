# Ranking the complete Z13 spaces under two older inventories

The [inventory analysis](inventory.md) counts the possible readings. A complete search can score all of them under an explicit model. This is a test of perfect rotation with historical sign counts and fresh sign assignments. It is intentionally stricter than the [error-tolerant experiments](validation.md). Exactness concerns encryption and the search. A finite spelling dictionary will play no role.

## Controls before the target

Preliminary inspection showed that no 13-sign window in either solved message has only eight different signs. Z408 goes down to ten and Z340 to nine. Of 378 and 328 windows respectively, 289 and 157 obey perfect rotation at the actual letter capacities. This check used the literal readings and the recovered order, excluding Z408's final 18 signs. Neither minimum appeared in the qualifying sets. These diagnostics motivated the two controls.

1. Use the qualifying windows with at least one repeated sign and at least five distinct signs. Hide the assignments of the repeated signs first and then the earliest remaining signs, five signs in total. Reveal the other assignments. Do not reuse any further information from the old keys beyond the sign counts per letter. Aim for 24 nonoverlapping examples in each solved cipher. Start in text order and always take the earliest remaining window. Count ineligible and overlapping windows separately. Record the number of letters actually hidden.
2. Use the held-out fifth of Brown followed by every 97th book starting at index zero, in file order. Give each 13-letter window a perfect cyclic encryption using the actual number of signs for each letter in the Z408 or Z340 profile. Exclude unrepresentable letters before computing profile fractions. Count the frequency of eight distinct signs, the exact Z13 multiplicities, the same three equally spaced copies of a single sign at 5, 7 and 9, and the full Z13 equality pattern. For a full reconstruction take the first 20 nonoverlapping distinct strings matching the multiplicities for each profile. Reveal no assignments. Letter positions can occur inside words. Keep the texts in the training portions completely out of this selection.

Use the same profile that produced each control. For each scoring rule report exact better and tied counts among readings, the candidate count, median rank and top 1, 10, 100 and 1,000. Ties span a rank interval. Use the pessimistic endpoint in the main totals. Report if the true text or any selected control also appears in the scoring corpus. Selection on an unusual frequency profile cannot be taken as a representative sample of English. No inference of confidence from the two control sets combined.

## Score and bounds

Use smoothed one- through five-letter transition probabilities from the [infill training split](infill-plan.md), mixed 80% books and 20% Brown. For a second score mix 75% of that estimate with 25% from the 1969 letters. Use the available prefix up to four letters. Quantize each negative natural logarithm to the nearest multiple of 1/4096 and add as integers. Break exact target ties by alphabetical order. The probability table ignores spaces and word breaks. Spellings absent from the training material still have positive probability.

Exhaustively cover the permitted assignments, using bounds on the sum of costs of partially filled contexts to skip branches that provably cannot reach the cutoff. Verify against direct enumeration on smaller instances. Check total coverage with separately counted feasible assignments. Ranking proofs refer to integer costs. The historical assumptions, training counts and conversion to integers are empirical.

## Target

Use both the Z408 and Z340 profiles in turn. Require that Z13 be extendible to Z32 under the joint rotation model in printed order. Compare the target space sizes with the prior independent counts. Retain the best 1,024 different Z13 texts under each score and each profile. Separately report overlap between models, sensitivity to the number of signs per letter and how many top texts were present in the source material. Check literal unit placements in Z32 as a follow-up. Success at recovering an unknown reading requires evidence beyond a leading language score. Do not identify a person on the basis of a string.
