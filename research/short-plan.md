# Exact conditional summation over all Z13 plaintexts

Both likelihood estimators in [the merge experiment](merge-plan.md) involve sampling. To check them against a deterministic calculation, compute the total probability of the Z13 sign pattern and every sign's letter distribution in the printed order. Use the same historical capacities, error rates and language models. Only examine the inferred letters after the held-out solved-window prediction test. Compare the two-letter and three-letter context models before increasing the context.

A, N, the crosshair, the circled sign and M can be assigned in 26⁵ ways. The three remaining signs appear once each in cells 2, 6 and 10. Every window of up to four consecutive letters depends on at most one of those three assignments. Group the language factors accordingly. The cipher likelihood is a product over plaintext letters, each of which can receive any subset of the three remaining signs subject to its capacity.

For one fixed outer assignment, let E(i), K(i), H(i) be the language weights times the one-letter changes in sign probability if the sign E, K, or hook is assigned to letter i. Write EK(i), EH(i), KH(i) and EKH(i) for the corresponding joint weights when two or three receive that same letter. These joint weights account for an overlap only once. For E fixed to i partition the inner sum into five cases.

- All three signs represent i.
- E and K represent i, with the hook elsewhere.
- E and the hook represent i, with K elsewhere.
- K and the hook share another letter.
- K and the hook take two distinct other letters.

The last case can use the product of the two remaining marginal sums minus their same-letter products. This gives all three marginals with a linear loop over letters. Prove the partition in Lean and compare a C++ implementation against direct enumeration in small alphabets. The summation is exact in scope. Numerical evaluations still use finite precision. Compare independent particle runs with that total and with its marginals. This is a check on an assumed family of models and does not imply that the author used any of them.
