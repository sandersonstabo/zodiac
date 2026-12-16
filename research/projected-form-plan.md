# Derive a closed form for all new single-substitution readings

These are exploratory rules inferred from the [projected searches](projected-spellings-plan.md). They agree with the enumeration after revising the case that uses every singleton. Prove or falsify them with the original cipher definitions. Ignore adjacent numbers in this theorem. A letter can be imperfect in the text. The shared key is still consistent.

Use the first-occurrence letters of X in sign order A E N z 0 K M [. The doubled signs are A N 0 with K added for the sixth link. The first six signs form the root. The ordinary requirements are eight different letters in the inventory intersection, doubled signs in ADEILNORST and the initial letter in LOS. A spare is a letter other than C with one sign in both inventories that does not occur in X. Use the [four sites theorem](../src/Zodiac/Projection/Witnesses.lean) on all other substitution positions.

* A substitution for the D in RADIANS is possible precisely if C and H are absent in X.
* All changes to INCHES need D absent on the doubled signs.
* Changing H is possible if C is absent. With C in X it requires E N z reading INC, K reading E at six links, neither K nor 0 reading S, and either a spare or at least one of L and O outside the root.
* Changing C is possible if M [ read HN, or if E N z read HES. Otherwise require H absent. In the latter case also require a spare, L absent from the root, O at M or [, or the combination A reading S, [ reading E and O absent from the root.
* Changing N adds a new reading only if M [ read CI, H is absent and there is a spare. The conjecture is that every one of these readings admits changing C instead. Distinct sites that can change the set individually need not all be necessary to cover their union.

Derive the exclusions from sign positions, the exact recovery formula for X from Y, and strict rotation through the repeated signs. For existence first try renaming a spare and C throughout a literal reading. Handle the remaining cases with explicit completions and bounds for each inventory. Separately check whether this classification of the union changes materially under insertions, deletions and adjacent swaps. No substitution probabilities are assumed.
