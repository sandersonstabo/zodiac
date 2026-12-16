# Whole readings versus the most likely letter at each sign

The first three-letter Brown estimate in the [transfer test](capacity-plan.md) gives the letters OFTHE when the individual most likely letters are read at the first five positions. A different rotation of the five links has similar support. These observations prompted this follow-up. OFTHE is a selected feature.

## Short message alone

Use the printed order, one letter per distinct sign and eight distinct letters. The four reset language models and two [after IS variants](boundary.md) assign nonzero probability to every reading, including ordinary words, incomplete words and misspellings. Each reading has the same sign likelihood under the restricted short model.

Find the 32,768 most probable complete strings in each of the six distributions. For each fixed assignment to signs A N z 0 M K, sum and maximize over E and the hook. They are eight places apart, so no factor in any model can involve both letters. Given six distinct choices there are 20 permitted letters left and the two additional letters must differ. Bound the remaining maximum by separately maximizing over those 20 for each of the two factors. Retain equality on a bound, with deterministic tie breaking on the complete text. For totals, multiply each allowed E weight by the sum of the hook weights less the one disallowed coincidence. Record probabilities of the complete top strings and the first five letters, their mass and their agreement with earlier independent totals. Compare with exhaustive enumeration on smaller alphabets.

## Test the group against Z32

Take the selections from X alone. With separate samples, use the weighted [common positions](extension-plan.md) to reweight the selected groups against the unchanged long ciphertext. At each observed shared prefix in Y, combine candidates having that prefix. For the completed prefix, the remaining likelihood multiplier for each candidate is the product of the three fractions of unused slots for its private letters. This calculation uses the same five fixed inventory and noise settings as the unrestricted extension test. Report how much weight the selected population retains, its leaders, the role of the opening five letters and whether the leaders reproduce across halves. Both X and Y keep their internal repetitions throughout.

The selected list is limited to the short-message leaders. A string outside the list could win after seeing Y. The unrestricted calculation supplies the denominator. The long-message calculation uses simulation, so neither the ordering within the selected group nor the estimated total supported weight is certified exact. No placement of word breaks enters the ranking.

## Additional opening comparison

The two span-three runs both rank OFTHE, ONTHE and INTHE first, second and third among openings. Include all 7,980 completions of each of those three in every joint test, plus all completions of any additional opening in the top three of the corresponding short fit. This selection follows inspection of X. Keep a single copy of a string appearing in multiple sets. Report the original 32,768 and each complete opening group separately. Use these larger groups to measure the change attributable to Y regardless of the shortlist cutoff. Record OFTHEDERECTOR as an example selected for its proximity to a conventional phrase, without changing its score.
