# Which O could be extra?

Under the assumptions of the [copied-sign test](copied-sign.md), every one of its 2,662 keys gives the following Y texts. The site numbers refer to printed Y.

| Sign omitted | Reading | Signs encoding I |
| --- | --- | --- |
| None | THIRTIYTWORADIANSANDAQUARTERINCH | J O O z |
| Y6 | THIRTYTWORADIANSANDAQUARTERINCH | J O z |
| Y14 | THIRTIYTWORADANSANDAQUARTERINCH | J O z |

**Rotations alone cannot choose which O to remove.** For each key these are the only two sites anywhere in Y that restore the rotations in both texts. Only the first gives an accepted literal wording. The [endpoint theorem](../src/Zodiac/Twins/Endpoints.lean) covers even cuts at private singletons. The preferred spelling has done real work. This does not establish a copying error.

## Why this happens

Suppose a sign occurs twice with no copy inside the gap. Fix a key. Cutting one or the other occurrence gives the same projected sequence for every letter if and only if the gap has no sign for that letter. Every other projection automatically agrees. On the one in question, the two projections differ by moving the sign across the projected gap. A nonempty gap starts with something different. Exchanging any two texts with the same projections preserves the rotation test for that key.

If a *different* sign in X carries that letter, the double forces failure. Consecutive identical signs in one projection require a one-sign cycle while X requires the other sign on that cycle. Erasing any other Y position leaves that contradiction. Thus if a cut at one endpoint works, the two endpoints are exactly the available cuts. See the [general statements](../src/Zodiac/Twins/Statements.lean) and [proof](../src/Zodiac/Twins/Unique.lean). Here X contains z, the partner sign for I. Neither a particular numeric interpretation nor any historical period counts enter the argument.

## Insert a known duplicate into solved passages

Follow the [plan](twins-plan.md). Use disjoint 13- and 31-sign windows with the same known key, five common signs each single in the longer window, and exactly two pairs in that window. There are 1,086 pairs in Z408, 39 in Z340 in reading order and 336 in printed Z340. Only 406, zero and 44 pass the intact rotation condition, respectively. No passing X has fewer than ten distinct signs. The actual X has eight. These are partial matches.

Duplicate one of 22 private singletons at each of 31 distinct placements in each passing pair. The damaged long window now has the same sign multiplicities as Y. Adjacent copies coalesce into one damaged string for counting. Keep both possible cut locations when repairing. If the rotation test still passes there is no detected error. For detected failures refit after single Y cuts with the known key.

| Insertions | Total | Detected | Only one site | Both ends work | Only those two | Only those two and identical projections |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All | 306,900 | 201,097 | 10,636 | 187,384 | 139,059 | 94,793 |
| Nonadjacent | 297,000 | 193,525 | 10,636 | 179,812 | 132,797 | 88,531 |
| Gap of eight indices | 15,325 | 11,113 | 648 | 10,274 | 7,720 | 4,872 |
| Sites 6 and 14 | 646 | 482 | 22 | 443 | 353 | 210 |
| Sites 6 and 14, letter also in X | 285 | 282 | 22 | 260 | 253 | 147 |

The last row corresponds most closely to the hypothesized O. Its 285 cases are drawn from just 248 distinct window pairs and 29 source Y windows. In the last column the earlier endpoint was actually inserted 85 times and the later one 62 times. Seeing this particular two-site ambiguity does not tell us which original we had. Zero cases reproduce **all three** pairs of Y positions exactly. These overlapping windows and after-the-fact restrictions give no population error rate. The final column and statement about the inserted site use a known key only.

[Pair rows](results/runs/twins/pairs.tsv) list the number of distinct X signs and the letters that failed intact. [Insertion rows](results/runs/twins/insertions.tsv) split each group by whether the letter occurs in X. Sum both values of `shared` for the unrestricted rows. In order after `shared`, the fields count insertions, detected failures, a unique repaired string, a unique position, both ends, only both ends, identical endpoint projections, identical projections with detection, identical projections with only both ends, the earlier or later insertion among only-both cases, and earlier insertions among the identical only-both subset. For the full set 16,898 detected failures yield a unique string. Adjacent copies explain the difference from 10,636 unique positions.

```sh
cmake --build build --target attestation_twins
time nice -n 12 build/attestation_twins research/results/runs/twins
ctest --test-dir build -R '^attestation_twins$' --output-on-failure
lake build Zodiac.Twins.Endpoints
```
