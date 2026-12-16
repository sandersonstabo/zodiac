# How far does ordinary letter frequency explain the E?

The [site test](short-sites.md) found many more apparently indispensable changes to the E in INCHES when weighting Z13 by word sequences than when counting readings equally. What happens if we forget word order and keep the letters just as common?

The primary comparison uses the same vocabulary and literal short spellings throughout. **18.85%** of newly available readings require changing E when all strings have equal weight. The figure rises to **59.84%** with independent letters at the frequencies of the writer mixture and to **96.52%** with sequences of complete words. Counting a common letter several times matters. The simple frequency model does not reproduce the concentration in the word model.

| Short-text weights | Can spell both units exactly | Added by one substitution | E alone works among additions | Circle has E within that group | E alone works among deletion additions |
|---|---:|---:|---:|---:|---:|
| Uniform | 17.85% | 24.25% | 18.85% | 27.60% | 19.28% |
| Writer, once per distinct sign | 3.19% | 11.59% | 31.00% | 24.98% | 32.82% |
| Writer, once per letter position | 0.58% | 6.10% | 59.84% | 40.58% | 61.53% |
| Z408, once per position | 1.56% | 9.76% | 67.16% | 39.66% | 69.26% |
| Z340, once per position | 0.41% | 4.68% | 61.82% | 40.86% | 63.31% |
| Writer, complete words | 0.0565% | 12.42% | 96.52% | 92.95% | 96.71% |

The first two numeric columns use the whole compatible short population as denominator. The next asks what fraction of the second column depends on the one E site. The fourth is a fraction of that subset. In the last column we replace the substitution experiment by its deletion counterpart. For the word-model rows the denominator includes all word divisions of each compatible short reading. Under the optional short spelling channel the key substitution comparison becomes 59.24% versus 95.27%.

The circle occupies three positions. Giving E a frequency factor at each of those positions can make E much more likely there than giving it one factor for the key entry. In the writer mixture the inferred share for the circle rises from 7.82% to 21.96% even before imposing the units. Actual word order introduces correlations between those three positions and the others. The experiment compares two explicit models. It does not attribute the whole remaining difference to a specific word or to author intent.

## Independent check

The [plan](short-frequency-plan.md) specifies the solved-message controls. For the [calculation](../src/short/frequency.py), take each partition of the short signs into groups with the same letter. A group assigned c contributes its frequency raised to the number of positions it occupies. For the letters outside the unit alphabet, we can add over all assignments without listing them. Choose the first group's letter freely, then subtract the cases where it equals each already assigned letter in turn. Those cases are disjoint since the other groups have different letters. Each equality adds the two exponents. For a single substitution, reduce the exponent of the affected position's group by one and sum the frequencies of the other letters.

This calculation recovers every uniform class count, including all 580 error-channel counts after the expected scaling. For each source, the unrestricted sum over the short partitions agrees with the sum after classifying all placements. A separate [test](../tests/short/test_frequency.py) enumerates assignments from a small alphabet, including more groups than available letters, and compares the changed and unchanged weights.

Run `python3 -m src.short.frequency build/inputs build/outputs/spacing/terms.tsv research/results/short/sites.tsv` to reproduce the [integer sums](results/short/frequency.tsv). In that file the base event includes the full compatible short population. The exact event requires both unit words. For either operation, new excludes those exact cases, only requires I5 as the unique site, and circle further requires the circle to stand for E.
