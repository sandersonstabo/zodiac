# Bay Area census index check • 15 December 2026

**No exact same-entry matches** for the [67 generated first and last name pairs](filtered.tsv) in the 1950 search results reviewed. This is a test of spellings against an incomplete index. It cannot establish anyone's location in 1969. A matching name alone would have no evidentiary connection to a crime.

## 1950 coverage

The [National Archives search](https://1950census.archives.gov/search/) returned 15,614 Bay Area schedule hits across 51 distinct surname queries. There were 425,534 machine entries and 48,744 transcription entries on those hits. A schedule can recur across queries and the two layers can cover the same people. These are processing counts. No raw census entries, addresses or family details were retained in the project.

| County including separately indexed cities | Schedule hits |
|---|---:|
| Alameda | 4,368 |
| Contra Costa | 1,735 |
| Marin | 571 |
| Napa | 277 |
| San Francisco | 3,880 |
| San Mateo | 1,379 |
| Santa Clara | 1,825 |
| Solano | 626 |
| Sonoma | 953 |

[Query audit](census.tsv) lists the 51 surnames. For each string in filtered.tsv, use its matching suffix in the audit and the remaining prefix as the given name. Both parts were checked against the [source lists](../names.md). For each surname, query the public /api/search endpoint with state CA, name in title case, size 700 and pages from 1 through the last result. Filter the returned county field using the [archive labels](https://1950census.archives.gov/api/county?state=CA), including Alameda city, Berkeley, Oakland, Richmond and San Jose. ODONALD reached the statewide search ceiling. The 14 separate local queries replaced that result. All final queries returned as many distinct schedule IDs as their reported totals.

The returned column counts results in the indicated scope before geographic filtering. In the Bay Area subset, uppercase each name field from the names and transcribe arrays, remove ASCII apostrophes and hyphens and split into A–Z runs. Across queries, 88 entries contained their queried surname as a token in any position. None contained both target tokens in one entry, even allowing extra middle names. Joining the runs and testing both orders against the complete target also gave zero.

The [archive FAQ](https://1950census.archives.gov/howto/faq.html) explains handwriting errors and omitted surnames for family members. This test does not reconstruct households, join names across rows, or read every original image. Spelling variants, omitted surnames, missed indexing and later migration all remain possible.

## Other years

- **1930.** Checked the [USGenWeb California transcription directories](https://www.us-census.org/pub/usgenweb/census/ca/) for all nine counties. The only relevant 1930 or 1940 directory located there was [San Mateo, ED 41-62](https://www.us-census.org/pub/usgenweb/census/ca/sanmateo/1930/). None of its 41 indexed lines contained a target pair. This covers one sheet. [NARA lists broader 1930 collections](https://www.archives.gov/research/census/1930).
- **1940.** No regional name crawl completed. [NARA's guide](https://www.archives.gov/research/census/1940/faqs) directs name searches to partner indexes. [FamilySearch terms](https://www.familysearch.org/is/legal/terms) require written permission for harvesting. [IPUMS](https://usa.ipums.org/usa/full_count/restricted_full_count.shtml) restricts full-count name fields.
- **1960 onward.** [NARA's 72-year rule](https://www.archives.gov/research/census) keeps individual returns closed. The first public census after 1950 will be 1960 in 2032. Census years before 1930 predate the birth windows used to generate this list.
