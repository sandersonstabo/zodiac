# Does a matching frequency table help?

A proposed 13-letter form in the [historical review](history/review.md) has exactly the same frequency table as Z13. One symbol occurs three times, three occur twice and four occur once. The positions are different. The source list contains five 13-letter forms and only one with this profile. Six of the 67 [filtered mechanical spellings](history/filtered.tsv) have the profile too. The latter were constructed to obey the position constraints.

## How much rearrangement is needed?

Erase the labels but remember the groups of positions. Choose three positions for a triple, six of the remaining ten for the pairs and one of 15 ways to pair those six. That makes 286 × 210 × 15 = 900,900 patterns. This count also appears in [another analysis of a different route family](https://modelmoot.com/t/top_lOXtpc9MQMVB). The [prior proposal audit](https://github.com/winchxyz/zodiac-z13-z32/blob/283893b0f6ebf50c8e84f2fa9a45e3311d04c398/REPORT.md) already rejected a direct reading and examined columnar transpositions.

I calculated the exact minimum swap distance from Z13 to **every** pattern. A step exchanges two letters. In one test they must be neighbors and in another they can be anywhere. A second starting set permits any of the 156 start positions and nonzero cyclic strides modulo 13. The last column counts patterns at the same distance or closer, among all 900,900.

| Starting order | Allowed exchange | Minimum for the published form | At least this close |
|---|---|---:|---:|
| Printed | Anywhere | 4 | 134,227 (14.90%) |
| Printed | Neighbors | 13 | 198,162 (22.00%) |
| Any cyclic stride and start | Anywhere | 3 | 876,642 (97.31%) |
| Any cyclic stride and start | Neighbors | 8 | 856,146 (95.03%) |

For the last two rows most other patterns can be made to fit with as few or fewer exchanges. This is a uniform comparison conditional on matching counts. It is not a distribution of real names. The [complete distributions](results/shape.tsv) count each pattern once even if many orders tie.

## What Z32 adds

For a text with this profile, the eight short signs must represent eight distinct letters. The triple is fixed. There are 3! × 4! = 144 possible assignments to the pairs and singles. These exhaust every short rearrangement that can fit a consistent key. I tested all 144 against the [four distinct direct long proposals](historical-screen.md). The key notation is in shared-sign order A, E, M, hook, crosshair.

| Long key | Four shared letters disagree | All five disagree |
|---|---:|---:|
| EMNVP | 36 | 108 |
| FIOEC | 36 | 108 |
| IWADI | 48 | 96 |
| NADAS | 72 | 72 |

No such reassignment even agrees at two signs. This version requires the rearranged short reading to be exact. Once it can itself contain errors, the search must allow a change in its frequency table.

## Allowing spelling changes anywhere

Let the short text be rearranged freely. Leave the long one in printed order. Count insertions, omissions and individual letter changes, including changes to one of the five shared positions in the long text. All four long proposals already satisfy their own repetitions. With different signs allowed to represent the same letter, how few changes can suffice?

| Short source | Pairings | Zero | One | Two |
|---|---:|---:|---:|---:|
| 41 published name forms of all lengths | 164 | 0 | 0 | 0 |
| 67 filtered strings | 268 | 0 | 5 | 9 |
| 3,935 mechanical strings | 15,740 | 8 | 247 | 1,538 |
| 950 wiki suggestions | 3,800 | 2 | 56 | 340 |

The minimum over the first row is three, attained twice. If the hook changes value it is still three. Ignoring the crosshair brings two pairings down to two. The counts include nested lists. An arbitrary rearrangement offers huge freedom, so surviving this test supplies little positive evidence. Even complete failure cannot exclude any individual, an alternate spelling, a different Z32 proposal or a different key rule.

## Why the calculation is exhaustive

[The distance search](../src/shape.hpp) represents each pattern with a triple mask and three sorted pair masks. The four remaining positions are singles. Breadth-first traversal of all allowed swaps gives the minimum path length because every edge costs one. The independent calculation over 144 labeled assignments uses the first unmatched occurrence of each desired letter for neighboring swaps. For unrestricted swaps it branches over all possible sources for the first incorrect position, leaving already correct positions fixed. Both reproduce the printed-order distances.

[The edit search](../src/packing.hpp) enumerates all subsets of the five links to be paid for as changes. For the rest, subtract the required multiplicities from the available letter counts, taking as many matches as possible. Assign the remaining short signs to letters to maximize the additional matches. Free groups consist of a triple, one to three pairs, and singles. For each group only the number of remaining copies of a letter matters, so trying one letter of each available count is exhaustive. Singles can fill any remaining slots. Subtract total matches from the larger of the proposed length and 13, then add the cost of the paid links. This formula includes length changes. Since the short order is free, any two unmatched letters can be paired as one substitution. Minimize across subsets. A released link that happens to agree anyway is also tested at zero charge on that link in another subset.

Run `build/shape` and `build/packing DIR` using the [same inputs](historical-screen.md). [Edit and assignment counts](results/packing.tsv) include both symbol-identity sensitivities. [One test](../tests/shape.cpp) checks swaps on position masks against direct exchanges. [Another](../tests/packing.cpp) compares the edit optimizer with full enumeration of all 6,561 three-letter keys on 180 varied cases, including missing letters and inactive links.
