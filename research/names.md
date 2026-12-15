# How informative is a list with no shared-key matches?

A [published comparison, section 6.4](https://thezodiacarchive.com/research/CRYPTANALYSIS.md) reports zero compatible pairs from 4,589 possible Z13 name strings and 111 selected Z32 readings. That rules out the particular pairings tested under exact shared substitution. The number 509,379 counts combinations, but all combinations involving the same string share its five-letter signature. They are highly dependent.

To see how much the choice of the 111 matters, I built a separate pool of 3,935 possible first-name and surname strings with an optional middle initial. Each fits the Z13 repeat pattern. They yield 2,585 different signatures. These are mechanically generated combinations. No person's identity or connection to the case is implied.

## Drawing 111 examples

I tested the name pool against every distinct 32-letter window satisfying the Z32 repeat pattern in the [two corpora](joint.md). For each population, N is the number of eligible long strings and H counts those compatible with at least one name. The last column draws 111 different strings uniformly at random without replacement. The probability of zero hits is C(N − H, 111) / C(N, 111).

| Population | N | H | Compatible pairs | No hit in 111 |
| --- | ---: | ---: | ---: | ---: |
| [Books](results/names-books.tsv) | 2,236,872 | 8,445 | 14,391 | 65.71% |
| Books with word breaks | 98,099 | 346 | 657 | 67.54% |
| [Speeches](results/names-speeches.tsv) | 1,060,018 | 3,746 | 6,451 | 67.50% |
| Speeches with word breaks | 40,284 | 119 | 186 | 71.98% |

The older comparison used a different name list and selected long strings on subject matter. Its second experiment also involved a language-model search. These probabilities apply only to the sampling model above. They show why a zero among hundreds of thousands of nominal pairings can be an ordinary outcome. They cannot calibrate that other search or estimate the chance of actual key reuse.

In the exploratory placement comparison, the real correspondence ranks 73 of 2,730 for books and 82 of 2,730 for speeches. It ranks fifth of seven in both when restricted to placements preserving the two [directed spacings](layout.md). Across all five-sign permutations it ranks 10 of 120 and 13 of 120 respectively. Both comparisons reuse the same name list.

## Testing fixed rotations

With freely sized rotations, 1,086 of the 3,935 name strings fit Z13 by itself and 1,079 also have at least one Z32 completion. None of the 14,391 name and book pairs or 6,451 name and speech pairs passes perfect cycling in both texts. Each collection has just one pair requiring a single broken transition. See [books](results/names-books-controls.tsv) and [speeches](results/names-speeches-controls.tsv).

Keeping the **number** of homophones per letter from either solved message adds a stricter condition. Leave the sign identities and rotation order free. The next check uses Z13 alone.

| Pool | Profile | Fits the counts | Perfect cycle | Exactly one break | Exactly two breaks |
| --- | --- | ---: | ---: | ---: | ---: |
| [3,935 name strings](results/names-short.tsv) | Z408 | 3,373 | 0 | 5 | 31 |
| Same names | Z340 | 3,013 | 0 | 0 | 22 |
| [2,581 book strings](results/books-short.tsv) | Z408 | 1,734 | 0 | 3 | 6 |
| Same books | Z340 | 1,673 | 0 | 0 | 5 |
| [943 speech strings](results/speeches-short.tsv) | Z408 | 689 | 0 | 0 | 3 |
| Same speeches | Z340 | 661 | 0 | 0 | 0 |
| Z408 printed extracts | Z408 | 378 | 289 | 83 | 6 |
| Z340 printed extracts | Z340 | 328 | 284 | 39 | 5 |

A break removes a required transition between consecutive uses of a letter. Other occurrences still use the same cycle. A single placeholder suffices to represent any positive number of unseen signs of a letter. In a valid cycle, any unobserved signs can be gathered into one unconstrained gap without breaking observed transitions.

Perfect cycles are especially hard to maintain when a sign repeats three times in five positions. The circled sign can only be alone under an exact printed rotation. Short pieces of the two long messages have different repeat patterns and are highly correlated. Their rejection rates show that the exact rule loses genuine examples. The small surviving counts are not a reason to single out individuals.

## Building the pool

- Take every different given name from 1900–1955 in the [Social Security baby-name data mirror](https://github.com/jsvine/babynames/blob/34f0fa95669f3806f43e540470a7b628906af950/data/name-counts.csv), both sexes, uppercased. This gives 23,902 strings.
- Take the first whitespace-separated field of the [1990 US surname list](https://www2.census.gov/topics/genealogy/1990surnames/dist.all.last) and the all-letter ASCII `name` field in `Names_2010Census.csv` from the [2010 US Census](https://www2.census.gov/topics/genealogy/2010surnames/names.zip). The union has 175,879 strings. The later data broaden coverage and are not a historical population estimate.
- For every length split, concatenate a given name, optionally one letter A–Z, and a surname. Keep length 13 and require equality at positions 1/12, 3/11, 5/7/9 and 8/13. There are 347 strings without the initial and 3,739 with it. Their union has 3,935 distinct strings since 151 can be split both ways.
- For efficiency, test within-part equalities first, then index prefixes by the letters required to equal suffix letters. Join only matching prefixes and suffixes. Deduplicate after concatenation. Treat each distinct string as one whole-word occurrence. Store only aggregate results from this experiment.
