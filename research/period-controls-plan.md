# Are the historical rotation restrictions calibrated?

The [local proof](../src/Zodiac/Local/Statements.lean) finds a unique connected wording even without Z13. It asks the same Z32 translation to admit both historical periods separately for every letter. Neither period is guaranteed to apply to a new cryptogram. Measure the cost of this assumption on known decryptions before inferring anything from uniqueness.

## Controls

Use every contiguous 32-sign passage in the first 390 deciphered signs of Z408 and all of Z340. Take Z340 in recovered reading order. Repeat separately in printed order with the letters permuted along with their signs, because the order of encryption and transposition matters. Include the literal key output with all spelling errors untouched. Separately report the subset with 29 distinct signs and no triples, matching Z32's histogram. Report overlapping placements as descriptive counts and identify the number of non-overlapping examples.

## Criteria

For each passage use each observed count profile, the simultaneous requirement, and both treatments of missing letters. Measure coverage by sign capacities alone, the subset of rotations for which no sign repeats, and whole rotations. Also check if each projection permits some freely chosen period. Check the repeated-letter distances and the failure of every required letter separately. Report how often the known answer would survive with allowances for one and two incompatible plaintext letters. These allowances relax the assumed rotations and keep the actual letters. They do not change spellings.

Repeat the 138 by 138 AND and PLUS wording search on Z32 alone with each individual profile. Keep the disjoint placements and the same phrase grammar. Record counts, witnesses and how many phrases overlap the simultaneous answer. The goal is to evaluate how conditional the one surviving wording is. These passages were used in deriving the profiles, so passing is a weak positive result. A rule that drops the known readings is a warning even under favorable conditions.
