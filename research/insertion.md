# Does a diagonal still win if we score the page during the search?

**The printed route leads every new comparison. The closest call is still uncertain.** In the books mixture with the Z408 inventory the estimated ratio of printed to native is 1.05 in the separate fits. Its log is 0.050, smaller than the estimated sampling error of 0.069. The second estimator gives 1.31, but fails an internal consistency check on the native route.

## What changed

The [original comparison](emission.md) with five-letter context had one reversal. A native stride on each cipher won a particular page-order comparison when the entire effect of the sign order was applied at the end. One group supplied about 23% of the estimated total for that native route.

The [follow-up](insertion-plan.md) retains the fitted error rates on the page, the same language distributions and all five routes. Process a route in reading order. For each candidate letter, insert its sign at its printed position among just the occupied cells for that letter. Multiply the language weight by the ratio of new to previous pattern likelihood. That ratio can exceed one. The [schedule proof](../src/Zodiac/Emission/Schedule.lean) gives the cancellation identity used by the [insertion calculation](../src/emission/insertion.hpp). Any positive intermediate scoring schedule with those endpoints gives the same final weight, with possibly very different sampling variation.

One estimator combines independent fits of X and Y by matching their signs. The other generates a joint assignment in both possible message orders. They both evaluate the joint probability including all shared signs and all absences. The page fit uses error 0.33 with Z408 and 0.66 with Z340.

## All routes

Entries are natural logs of joint pattern probabilities. In each pair the first value uses independent fits and the second uses a joint assignment. Higher is better. Native applies the short stride and the two-row diagonal. Long keeps the printed short route and changes the long route only. Left shifts that long route to the other alignment. Projection uses the [projected order](diagonal.md) on both.

| Training and inventory | Printed | Native | Projection | Long | Left |
|---|---:|---:|---:|---:|---:|
| Books, Z408 | −63.108 / −62.984 | −63.157 / −63.255 | −63.607 / −63.313 | −63.452 / −63.332 | −63.545 / −63.480 |
| Books, Z340 | −63.509 / −63.490 | −64.615 / −64.589 | −64.321 / −64.180 | −64.457 / −64.361 | −64.133 / −63.974 |
| Brown, Z408 | −63.122 / −62.894 | −64.013 / −63.993 | −63.309 / −63.478 | −63.258 / −63.529 | −63.496 / −63.545 |
| Brown, Z340 | −63.358 / −63.488 | −64.655 / −64.650 | −64.227 / −64.055 | −64.443 / −64.237 | −64.096 / −64.113 |

The other three printed to native ratios in the independent fits are 3.03, 2.44 and 3.66. In the books and Z408 native run the largest group now supplies 3.23%. Deleting one group puts the log probability between −63.182 and −63.153. The printed route ranges from −63.131 to −63.103. Those ranges describe sensitivity to deletion. They do not provide confidence intervals.

Two warnings matter.

* With Brown and Z408 on the long route, group 94 carries 34.62% of the independent estimate. Its individual X and Y weights look ordinary, but its joint contribution is about 81 times the median. Omitting the largest group changes −63.258 to −63.675. The joint run gives −63.529 and a largest share of 6.2%.
* With books and Z408 on the native route, the joint calculation in X then Y order gives −63.094 and reversing the order gives −63.448. They estimate the same probability. The raw probability difference is 4.54 estimated standard errors. Nominal errors can miss rare large contributions. The small lead for printed order in this setting therefore remains inconclusive.

The [independent table](results/emission/inserted.tsv) reports every deletion range. The [joint table](results/emission/direct.tsv) gives both block halves, the maximum share and the message-order discrepancy. This experiment uses the full number of signs per letter in both messages. The [restriction study](sparse.md) changes that assumption for X.

## Reproduction

Run these commands after the [input preparation](emission.md). The raw tables contain one row per group and condition or per block and direction.

```sh
d=research/results/emission
build/emission_merge books 5 all 16384 12 128 884889611 insertion >"$d/insertion-books5.tsv"
build/emission_merge brown 5 all 16384 12 128 17537551 insertion >"$d/insertion-brown5.tsv"
build/emission_target brown 5 65536 176 90563564 insertion >"$d/direct-brown5.tsv"
build/emission_target books 5 65536 176 51152546 insertion >"$d/direct-books5.tsv"
python3 -B src/emission/sensitivity.py "$d" insertion
python3 -B src/emission/sensitivity.py "$d" direct
```
