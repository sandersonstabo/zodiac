# How much of the proposed run is actually necessary?

Removing all four optional links does **not** produce a pair of exact early-word readings on both sides of the supplied phrase. With a further spelling change outside that phrase, exactly **18** pairs survive the observed inventories. Every one of those 18 needs at least two very short tokens in a single outside section. Requiring at most one in each section leaves **zero**.

These are [Lean theorems](../src/Zodiac/Sections/Classification.lean) about a small, explicit model of the two messages. We fixed the wordings and positions in the [plan](unlink-plan.md) after studying them under stronger constraints. There is no claim that these are the only possible wordings, that the inventories transferred, or that the historical writer used any of these strings.

## Separate signs from extra coincidences

X means the 13 letters, Y the 32 letters. Use a single letter assignment to the signs of both messages. The five signs A, E, M, z and [ actually occur in both. Keep the eight X signs distinct in plaintext. Require a full rotation of signs in Y for each letter, testing both sets of observed sign counts. Only first appearances are used for X. Cycle orders may differ between tests. Expanded counts raise a missing letter's capacity to one. The [inventory proof](../src/Zodiac/Inverse/Inventory.lean) derives a counting and distance test equivalent to actual cycles.

We can remove **all** the additional equalities at Y26 without changing the two literal ciphertexts. In a comparison of X1–6 with Y26–31, the second and fourth positions match automatically. The others can be varied independently.

| Label | Optional equality | Reason |
| --- | --- | --- |
| C | X1 = Y26 | C would share A's letter |
| L | X3 = Y28 | L would share N's letter |
| P | X5 = Y30 | P would share the tripled sign's letter |
| W | X6 = Y31 | W would share K's letter |

An omitted link may still happen. The five-letter run asks for CLP. The six-letter run asks for CLPW.

## All short readings within one edit

Use words from [the seven early letters](attestation.md), still allowing at most one token of at most two letters in X. With any subset of the optional links and either inventory choice, only ONE INCH AND A RADIAN at Y9–25 survives. The previously tested TWO RADI?NS AND AN INCH at Y7–25 admits no X in this test, even with the links off. The [proof](../src/Zodiac/Unlink/Classification.lean) establishes both necessity and existence of complete joint keys.

| Literal X | Interpretation | Required edit | Which links can be required |
| --- | --- | --- | --- |
| OUTWERENEFTON | OUT WERE LEFT ON | Replace N at X8 | Any |
| OUTWERENESTON | OUT WERE REST ON or OUT WERE WEST ON | Replace N at X8 | Any |
| OVERUFUNUSEON | OVER FUN USE ON | Delete U at X5 | C and L, either or neither |
| OVERUGUNUSEON | OVER GUN USE ON | Delete U at X5 | C and L, either or neither |

The edit is in the interpretation only. For example, the last two raw strings have U in all three places X5, X7 and X9. U at X5 and F or G at X6 each have just one available sign in at least one profile. They cannot be assigned to a second sign at Y30 or Y31. The [two construction witnesses](../src/Zodiac/Unlink/Examples.lean) achieve C and L simultaneously.

## Four matching letters come back

When the ending Y26–32 has an exact early-word split, its first four letters must match X1–4 even if no optional equality is required. [The proof](../src/Zodiac/Unlink/Endings.lean) uses these facts.

- The sign C occurs twice in Y. Its letter must have equal positive period in both inventories.
- Y27 and Y29 come from X2 and X4. They give either U and W or V and R. All four available signs for N have already been used in the supplied phrase. Y28 cannot be N.
- Among the allowed exact endings, these constraints force OUTW or OVER. This recovers the C and L equalities.
- The sign at Y26 repeats at Y1. With O there, the opening Y1–8 needs exactly three O letters to complete its cycle. None of the exact word splits has that count.

For an OUT reading, permitting one more edit on either side of the supplied phrase forces the ending OUTWEEK. This recovers P as well. The proof [requires the expanded inventories and excludes W](../src/Zodiac/Sections/Observed.lean). An occurrence of K in this model is already an extra assumption.

## Exactly eighteen with the observed inventories

Keep the short-word cap on X. Drop it on the two Y sections. Require one section to consist of exact words and allow one edit total outside the supplied phrase. Concatenate the raw opening, ONEINCHANDARADIAN and the raw ending in this table. Each row is a Cartesian product.

| X | Raw openings | Raw endings | Pairs | Actual extra equalities |
| --- | --- | --- | ---: | --- |
| OVERUFUNUSEON | GOIETCES, GOIETCIS, GOIETCPS | GVORTOO | 3 | None |
| OVERUFUNUSEON | OOOETCES, OOOETCIS, OOOETCPS | OVERIGO, OVERISO, OVERITO | 9 | C and L |
| OVERUGUNUSEON | OOOETCES, OOOETCIS, OOOETCPS | OVERISO, OVERITO | 6 | C and L |

The first row uses GO I ETC followed by ES, IS or PS. GVORTOO can be read as GO OR TOO with V changed to O. The other rows change the first O to T to get TOO ETC followed by ES, IS or PS. Their endings read OVER I followed by GO, SO or TO. These are mechanical word splits. They make a poor case for intentional prose.

The [necessity proof](../src/Zodiac/Sections/Upper.lean) uses all literal letters and their capacity and rotation constraints. The [inverse edit search](../src/Zodiac/Sections/Projection.lean) includes adjacent swaps across word seams. The [witness checks](../src/Zodiac/Sections/Evidence.lean) and [word constructions](../src/Zodiac/Sections/Construction.lean) show every pair is attainable. [Count](../src/Zodiac/Sections/Classification.lean) proves the exact answer for all 16 subsets. With P or W required it is zero. Otherwise requiring C or L leaves 15. Asking for none leaves 18. [Tokens](../src/Zodiac/Sections/Observed.lean) excludes **every** possible split with the short-word limit on both Y sides, including alternative interpretations.

## Size of the search without optional links

| X | Observed extensions | One extra edit | Expanded extensions | One extra edit |
| --- | ---: | ---: | ---: | ---: |
| OUTWERENEFTON | 80,708,619 | 0 | 6,967,761,784 | 83 |
| OUTWERENESTON | 157,323,705 | 0 | 10,996,959,520 | 41 |
| OVERUFUNUSEON | 50,489,060 | 12 | 5,450,500,470 | 20 |
| OVERUGUNUSEON | 25,540,920 | 6 | 3,991,568,820 | 8 |
| Total | 314,062,304 | 18 | 27,406,790,594 | 152 |

The expanded set includes the observed one. Of its 152 distinct pairs, 16 admit the cap on both Y sections in the computational scan. The table counts decoded strings under a given setting, ignoring possible orders of unseen signs. The large denominator is **not** evidence for the small numerator. We deliberately conditioned on a supplied wording, its placement and a highly restrictive vocabulary. The early vocabulary misses many real [controls](attestation.md).

## Counting and verification

The nine remaining signs are C, 9, J, |, #, k, L, P and W. The printed O already has the letter C from the supplied phrase. Charge each sign once. The letters at C and 9 must complete their cycles entirely in Y, so they cannot use a sign exclusive to X. Both have equal positive periods between the two inventory tests. Choose their letters, deduct demands already fixed and then place the remaining copies of C's letter among J, |, # and k. If 9's letter differs, place its remaining copies anywhere still open, including free positions of L, P and W. If the two letters coincide, completing the first cycle already accounts for both. The second repeat has one copy shifted from Y1 to Y26 and no extra occurrence in the tail. Fill remaining positions with bounded multiplicities using the [ordinary slot count](../src/runs/complete.py).

Separately, generate exact word splits on each side, require the other side to respect the same first two signs, reverse one edit anywhere in it, then check the resulting key by explicit rotations. Deduplicate by the literal Y within each X and inventory. The [full output](results/runs/attestation/outer-readings.tsv) keeps multiple word interpretations separately. [All subset totals](results/runs/attestation/links.tsv) distinguish the side that needs changing. The two original run lengths also agree with the [earlier direct enumeration](outside.md).

After the [outside check](outside.md), run

```sh
python3 -B src/runs/unlink.py data build/attestation
PYTHONPATH=src/runs python3 -B -m unittest discover -s tests/runs -p test_unlink.py
```

Lean certifies the observed outcome, the optional-link classification of X, the incompatibility of two exact Y sections, and the OUTWEEK restriction across both inventories. The large extension totals and the expanded count of 152 are computational results.
