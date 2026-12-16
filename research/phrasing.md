# Testing NOT and MAN as words

This test changes the [two-letter restoration](fills.md) by requiring word boundaries before and after both anchors. A published interpretation discussed in [the anchor review](anchors.md) splits MAN out of a longer name, so this is a different hypothesis. Compare independent words, successive word probabilities, and the same successive probabilities after the cue IS. [The plan](phrasing-plan.md) defines the smoothing, document boundaries and 30% substitution mixture.

## Check on real phrase boundaries

The [held-out phrases](results/phrasing/controls.tsv) have genuine 3, 3, 4, 3 letter blocks. The second and fourth are single words. In the first and third, the model is free to choose where words separate. The actual cue and actual two intervening words are known on the book controls. Under literal spelling the book model with the cue ranked the actual two letters first 3,810 times in 4,209 trials. One book supplied 2,684 trials. The mean of the 13 book accuracies is 91.28%. Giving each of 3,228 distinct texts equal weight yields 88.99%. Real boundaries and correct given letters make this a much easier task than deciphering a whole cryptogram.

## Two different spelling changes

For Z13 with IS supplied, both literal models rank IR seventh. Both put AF first. Both models with one possible change [favor AY](results/phrasing/comparison.tsv), yielding the mechanically consistent AAMNOTONOYMAN. That key reading still needs [at least five skips](free.md) to include the two long units.

The [block contributions](results/phrasing/parts.tsv) clarify why these are leads. Conditional on a substitution in ONOY, ONLY supplies 99.74% of the book weight and 99.55% of the writer weight. Conditional on a substitution in AAM, I AM supplies 91.82% and 74.20%. Those two corrections cost separate changes. The one-change model cannot endorse both at once.

[Lean verifies the product rule](../src/Zodiac/Phrasing/Product.lean). With both anchor words fixed, each literal segmentation on one side can be paired with every segmentation on the other. The score sums their products. With 70% unchanged spelling and 30% chance of one substitution at one of seven sites, use weights 1,225 for the literal pair and 3 for each of 175 different replacements. The common denominator is 1,750. The resulting identities work on integer weights after clearing a common denominator. They do not establish the empirical word probabilities or the assumed boundaries.

The [competition](competition.md) now admits both changes while giving all other short texts the same allowance.

```sh
OPENBLAS_NUM_THREADS=1 build/neural/bin/python -m src.fills.phrasing build/inputs build/fills
OMP_NUM_THREADS=8 build/fill_phrasing build/inputs build/fills
python3 -m src.fills.context build/fills research/results/phrasing
```
