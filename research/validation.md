# Can spelling tolerance recover a known answer?

**A single mismatch helped short guesses in a small selection test. For 32 characters, mixing flexible guesses into the same ranking buried many good answers.** These results use synthetic signs with the right repeat counts and known wording. They depend strongly on what competes with the answer.

## Can we find the passage at all?

In the [coverage check](results/coverage.tsv), the two partitions of Brown, fourteen letter transcripts and the opposite solved message together contained the exact literal text of 32 out of 706 short windows and zero of 668 long ones. Allowing the proposed conventional forms raised 32 to 42. A collection of this size cannot supply most answers verbatim even when we already know them. This motivates building phrases and testing external clues.

## Can we recognize an answer when offered?

Follow the [plan](validation-plan.md). Offer the conventional version of a true passage among distinct alternatives from held-out Brown documents. The figures below count first places, with rejected answers counted as losses. Alternatives are sampled at 8,192 per length. A method allowing a gap also sees the shorter and longer sets. Decoys identical to the answer are skipped. The number after the slash is the number of first places against a separate pool of all distinct windows from the later letters, a smaller pool with very different language.

| Repeat counts like | Cases | Exact | One change | Two changes | Include gap | Similar sounds | Add 1969 prose | Add opposite solution | Exact with 1969 prose |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Z13 | 80 | 60 / 60 | 64 / 73 | 50 / 63 | 35 / 58 | 35 / 56 | 50 / 60 | 53 / 64 | 60 / 60 |
| Z32 | 668 | 158 / 419 | 2 / 97 | 0 / 88 | 0 / 66 | 0 / 59 | 10 / 35 | 13 / 45 | 198 / 419 |

A strict key admitted 60 of 80 and 521 of 668 normalized answers. One substitution admitted 75 and 596, two admitted 78 and 605. Gaps raised these to 80 and 668. Coverage alone would give a misleading picture. For the Z32 profile, the average counts of compatible Brown rivals were 2.1, 92.0, 1,447.0 and 4,549.1. A rare word can be much less probable under ordinary English than a common phrase that needs a correction.

The Z13 controls use only 39 Z408 and 41 Z340 windows. Only those literal windows had enough repeated letters to form a triple and three disjoint pairs. No 13-character example has the true Z13 placement. The Z32 controls admit all 668 passages. In both cases the signs are freshly assigned to positions that have the same literal letter. The printed order of a real message can violate this model. The first-place rate measures ranking among the alternatives offered, with the true answer artificially supplied. It gives no probability of a 1970 decryption.

In the control with the actual sign patterns, 13-character fragments are usually much harder to recognize. Just 10 of 706 conventional readings ranked first against Brown under the strict method. The 32-character ones have more restrictions than Z32 on average. Strict ranking put 337 of 668 first and one change put 387 first. Testing only those actual samples would have suggested a different decision for Z32.

After seeing the initial scores, I added an exploratory comparison. Subtract the general English score from an adapted language score. This asks whether something sounds especially like the writer compared to ordinary prose. Under strict substitution it ranked 323 of 668 Z32-profile readings first against Brown, but only 301 against the later letters. The unadapted strict method beat it on the latter. That reversal makes this a weak basis for selecting a winner.

## How the test works

[Full distributions](results/validation.tsv) give each cipher, length, alternative collection, sign design, reference form and ranking method. The changed subset includes windows with at least one proposed edit. Positions are midranks. The reported median is the upper middle rank with failures placed last and printed as zero if the median is a failure. Each failure contributes zero reciprocal rank. An independently solved route is supplied. There is no hidden key or spelling check inside the scorer. Cases overlap. One source passage can influence many rows.

[Language model](../src/language.hpp) uses up to four preceding letters, smoothing each conditional frequency with eight counts from the next shorter context. Unigrams have half a count per letter. Windows start with empty context. Sum natural log probabilities and scale to the cipher width. The author model mixes one quarter from 1969 transcripts at each character. The peer model mixes one tenth from the opposite solved cipher into the author model. The seven letters are held fixed across the two targets. Several postdate the solved messages, so this measures style and cannot simulate an investigator in July 1969.

[Scoring](../src/slips.hpp) charges six per mismatch or gap. One gap is available only for unequal lengths. The sound option discounts a mismatch by one within the same broad Soundex group, including a residual group of vowels, H, W and Y. It approximates sound similarity at one letter only. For a repeated sign choose a most common letter and break ties in favor of more within-group matches. The exact, one and two models use only equal lengths. The gap model adds unequal lengths. Sound, author and peer include gaps. The strict variants allow no edits. The exploratory contrast variants use the sound penalty when permitting errors. A wrong symbol and a substituted letter can be indistinguishable. The solver reports only how much must change.

[Sampling](../src/trials.hpp) shuffles candidate start positions with the fixed seeds in the source, suppresses duplicates and stops at the requested size. It never joins documents. Random signs use a separate seeded generator, drawing feasible repeated letter groups then assigning the remaining individual signs. Both are deterministic. The letter pool includes the seven texts dated April 1970 through March 1971 listed in the loader. It can contain quoted or disputed material.

## Reproduction

Give `build/validation` the path of a directory containing `brown/` and `letters/`. The ordinary output is the ranking file. Append `--coverage` for the discovery check. The build can use OpenMP. The tests include the rank treatment of ties and exclusions, the normalization of language probabilities, gap minimization and an independent feasibility check for every synthetic example.

- Extract [NLTK Brown](https://raw.githubusercontent.com/nltk/nltk_data/gh-pages/packages/corpora/brown.zip), SHA-256 `a9b275f9b3b95d7bd66ccfb7cd259f445a13bbe5d1f4107aba09fd3e8364bafa6`. Use [the corpus of 1961 American English](https://www.nltk.org/book/ch02) with every fifth document in cats.txt held back, starting with the fifth. Strip tags and retain ASCII letters, giving 3,794,543 training letters and 951,385 held out.
- Download the fourteen filenames listed in [the loader](../src/language.hpp) from the [pinned letter archive](https://github.com/doranchak/zodiac-killer-ciphers/tree/64e8da01dec711d432cc0129dcd6e8a2bf72cf88/docs/letters). Concatenating unmodified bytes in filename order, the seven earlier files hash to `f7b58d73553183fa27135386c42e91c19591d60f8ea900b40cc6696532b29ec1`, the seven later ones to `ce95d9fac672c9855a9c1152b661a24f8742b47d0da691cf3170d5cfd5c55f94`. These yield 7,362 and 4,267 letters. This run deliberately preserves the published transcription. For example, the [December scan](https://www.zodiackiller.com/BLHR.html) says LOSE where the file has LOOSE. An isolated spelling in a transcript requires a visual check.
