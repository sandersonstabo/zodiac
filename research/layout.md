# Recovering three masked positions

Z13 and Z32 share five sign types in the [Oranchak transcription](../data/sources.md). In Z32 they all fall in printed columns 8 through 12. In particular, M is directly above E, and A immediately precedes M. I checked the sign order and alignment against the [April scan](https://commons.wikimedia.org/wiki/File:Zodiac-name.gif), the [June scan](https://commons.wikimedia.org/wiki/File:Zodiac-Colour-SFC.jpg) and the [higher-resolution photograph](https://zodiackillerciphers.com/high-resolution-map-cipher/). Columns start at 1 on the left of each line.

| Sign | Z13 positions | Z32 position | Z32 row | Z32 column |
| --- | --- | ---: | ---: | ---: |
| Hook `[` | 10 | 8 | 1 | 8 |
| A | 1, 12 | 9 | 1 | 9 |
| M | 8, 13 | 10 | 1 | 10 |
| E | 2 | 27 | 2 | 10 |
| Crosshair `z` | 4 | 29 | 2 | 12 |

## A reproducible puzzle

Cover all 15 upright capital letters that appear exactly once in Z32. Keep the hook and crosshair fixed. We know A, E and M belong somewhere among the hidden positions. There are 15 × 14 × 13 = 2,730 placements for the three. Two observations single out their actual positions.

1. Keep the shared signs between the hook and crosshair columns, inclusive.
2. Retain at least one adjacent ordered pair and one ordered pair with a single intervening character from Z13. Both endpoints of each pair must be shared signs. Count distances in the original line sequence, without removing other signs.

Only **one** placement passes. This is a retrospective observation. Both rules were chosen after inspecting the data. The one-in-2,730 count is not a calibrated chance of coincidence or evidence that a key was reused.

## Check it by hand

The eligible adjacent pairs in Z13 are `AE` and `AM`. The eligible pairs two places apart are `E.z`, `M.[` and `[.A`, where the dot means any single intervening sign.

- `M.[` would put M in position 6. That position is occupied by a repeated sign.
- `[.A` would put A in position 10. Position 11 is a mirrored F, so neither required adjacent pair could follow.
- This leaves `E.z`, forcing E into position 27. Position 26 is a repeated C, ruling out `AE`.
- We therefore need `AM`. In columns 8–12 the remaining eligible positions are 9, 10, 25 and 28. Only 9 and 10 are consecutive.

The seven placements preserving both spacings before enforcing the columns are in [gaps.tsv](results/gaps.tsv). Each string identifies the original Z32 slots receiving A, E, M, hook and crosshair, in that order. The number is the inclusive column span. Printed order joins the two Z32 rows. Removing the single placement across that break leaves the same unique answer.

## Sensitivity to the choices

| Pool of available Z32 slots | Placements | Span ≤5 | Both directed spacings | Both tests | Both tests, direction free |
| --- | ---: | ---: | ---: | ---: | ---: |
| Any five of 26 singletons, in order | 7,893,600 | 99,120 | 50,216 | 3,040 | 12,378 |
| Three upright capitals and two other singleton signs | 300,300 | 3,936 | 2,685 | 179 | 723 |
| Three upright capitals with the two special signs fixed | 2,730 | 60 | 7 | 1 | 13 |

The width test allows any five consecutive columns. With the two special signs fixed these must be columns 8–12. Direction free means either orientation is allowed independently for each pair. The [enumerator](../src/layout.cpp) checks the entire pool, preserving original repeat positions. [Raw counts](results/layout.tsv) and [corpus scores](results/books.tsv) use the same sign convention.

The layout is relevant to interpretation of language scores. Under a common key, both messages have the same plaintext digram at `AM` and the same plaintext letters either side of a one-letter gap at `E.z`. English has preferences about which letters appear close together. Giving a candidate pair both constraints can make ordinary text look unusually compatible.
