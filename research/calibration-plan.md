# Calibration after the exact primary score

The observed Brown sample with two letters of history has inclusive rank 41 out of 2,730. Both 24-million-draw sampling runs missed its full score or its rank. Keep the exact statistic, including rare readings. To measure how often a planted case does at least as well as the actual arrangement, use 41 as the descriptive cutoff and count the number of other placements at least as good as the one labelled AEM.

Evaluate the six arrangements of the actual three capitals first. Select 16 more unordered triples uniformly without replacement from the remaining 454 using a fixed seed, and evaluate all six internal orders for each. The weighted sum of inclusive hits on these sampled triples, plus the count on the observed triple, estimates each rank. This first sample will also be used for the separate four- or five-distinct-letter diagnostic. Use only the fixed sample for mean rank estimates.

Continue evaluating triples in that same random order until the actual label has at least 41 rivals or all 455 sets have been examined. Hence every reported top-41 decision is exact up to floating-point arithmetic. A near tie will be flagged and rechecked. Also count top-10 decisions. No test assumes that an unexamined triple loses. If the cost permits, evaluate further sets for more precise ranks.

Compare all 77 planted shared-key trials with their 77 independently encoded counterparts. These examples use real overlapping letters from solved messages with artificial sign assignments. They do not model the decision to write a name or the subject of the July hint. This calibration was designed after measuring the observed rank and before running the planted ranks.
