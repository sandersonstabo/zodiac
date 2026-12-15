# Reproducing the joint tests

All paths below start at the project root. The [four ciphertexts](../data/sources.md) use case-sensitive sign identifiers. Positions in research notes start at one. Source rows, book shard numbers and letter offsets in scanner output start at zero.

## Build and test

Use a C++20 compiler, CMake 3.20 or later and the GMP C++ development files. I ran the analysis on an AMD Ryzen 7 9800X3D with GCC 13.3 and GMP 6.3. The workspace has a local build. To rebuild on Ubuntu without installing packages system-wide, `apt-get download libgmp-dev` in a temporary directory and unpack the downloaded package using `dpkg-deb -x` into `build/deps`. The prefix argument below can be omitted with a system install.

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DCMAKE_PREFIX_PATH="$PWD/build/deps/usr"
cmake --build build --parallel 6
ctest --test-dir build --output-on-failure
```

The scanner checks 64 offsets at once when the compiler enables AVX-512BW and VBMI2. Other processors use the portable implementation. Configure with `-DNATIVE=OFF` to disable native compiler flags. I repeated the complete scan with generic x86-64 code. Both match files were byte-for-byte identical to the vector results. No second machine was required.

## Tests requiring no external corpus

```sh
build/rotation > rotation.tsv 2> conflicts.txt
build/layout > layout.tsv 2> gaps.tsv
build/inventory > inventory.tsv
build/reverse > reverse.tsv
build/reorder > reorder.tsv
build/tolerance > tolerance.tsv
build/reverse "OF DORSET AND WAS THE DAUGHTER OF ONE OF"
```

Compare the outputs with [the saved tables](results/). The last command tries a known false match. Each repeated sign has the same value, but a perfect cycle already fails inside Z32. The counts under one or two breaks refer to exact minimum exceptions. The program does not score English.

For [the circle variants](results/circles.tsv), pass both ciphertexts as quoted arguments to `build/rotation`. Replace the three `0` symbols in order with each pattern in the first column. The actual order row is `[AMEz`. For each rank count all 120 rows scoring at least as high as that row. To check separate hooks, replace the hook in Z32 with `]`. This gives [24 rows](results/hooks.tsv) with the actual order `AMEz`. The two-triple result follows from [the sign conflict list](results/conflicts.txt) because no other minimal conflict uses only Z13 signs beyond the internal Z13 constraints.

## Preparing text streams

The input to `build/scan` is one line per document. Give each line an identifier starting with a decimal shard number, a single tab and the raw document bytes. Replace internal line feeds by spaces. The scanner folds ASCII a–z to A–Z and drops every byte outside those letters. A word edge occurs at the document boundary or when a dropped byte separates two letters. This is a mechanical rule. Accents and punctuation can also produce edges. No window crosses a document boundary.

- **Books.** Use the 23 training shards of [this PG-19 Parquet snapshot](https://huggingface.co/datasets/emozilla/pg19/tree/d2f3c93e25bc848bd62bec2aa27a6bec14f4faf4/data) in filename order. Read only the `text` column in stored row order. Encode text as UTF-8. The identifier is the integer shard number, a colon and the row number within that shard. I used PyArrow 20.0.0 and checked the downloaded shards against their published SHA-256 digests. See [the dataset description](https://github.com/google-deepmind/pg19).
- **Speeches.** Use the bound edition of [Gentzkow, Shapiro and Taddy's Congressional Record](https://data.stanford.edu/congress_text). In [hein-bound.zip](https://stacks.stanford.edu/file/druid:md374tz9962/hein-bound.zip) read `hein-bound/speeches_043.txt` through `speeches_090.txt` in ascending order. Skip each header. Split nonempty lines at the first pipe into a numeric speech ID and a body. Preserve the body bytes, including any further pipes and the carriage return if present. Use `0:` followed by the speech ID through Congress 66 and `11:` followed by the speech ID thereafter. I checked each decompressed file against its ZIP length and CRC.
- **Names.** Follow the [construction rules](names.md). For each sorted distinct 13-letter string output the four tab-separated scanner columns with identifier `0:0`, offset 0 and word-edge flag 1. Append only the 32-letter rows of a corpus match file before running the joint comparison. This input has no meaningful half-sample split, so omit both half columns from the scores with `cut -f1-5,8`.

## Processing a collection

Pipe one collection's document stream to the first command. Use separate output paths for the two collections. The large external datasets and generated text windows are not part of the project.

```sh
build/scan > matches.tsv
build/joint pairs.tsv < matches.tsv > scores.tsv
build/evidence < pairs.tsv > controls.tsv
build/short < matches.tsv > short.tsv
build/reverse --windows < matches.tsv > reverse-corpus.tsv
```

| Stream | Documents | Letters | Z13 occurrences | Z32 occurrences |
| --- | ---: | ---: | ---: | ---: |
| Books | 28,602 | 8,710,939,518 | 14,702 | 2,420,591 |
| Speeches | 11,737,013 | 4,400,578,321 | 4,351 | 1,194,773 |

The scanner emits document ID, letter offset, a 0/1 flag for word edges at both ends, and normalized letters. It emits the short matches of a document first. The following SHA-256 digests include all four fields and the final line feed.

| File | SHA-256 |
| --- | --- |
| Book windows | `e23ac354eefe80fb205ea490c59d5f0426037a791b2d695c769e5990ef069621` |
| Speech windows | `b8fcc137e302f6d063677f625fea0a8ec3d5f47b0189b5049ecdf9eca2b920e2` |
| Name windows | `c213d6bb24771e31318fae1e9aa8ace35abfe07dfcab46a0a2537dadb66e5152` |

The [two book examples](joint.md) are at shard/row/offset 0/271/68509 and 4/1035/37029 for the first pair, then 6/681/102133 and 10/1224/40462 for the second. A string can occur in more than one book.

## Reading the tables

- The [joint counter](../src/joint.cpp) deduplicates each length separately. In `placement` and `order` rows, `assignment` gives the original Z32 slots receiving A, E, M, hook and crosshair, respectively. The real row reads `AEM[z`. The occurrence score sums the product of the two string frequencies. Word and split scores count a string once if it appears in the corresponding subset. The two halves are shards 0–10 and 11–22.
- The pair file lists only matches for the real assignment. The two deficit fields count how many slots would have to be added where usage exceeds that letter's solved capacity. A zero permits unused signs. I reconstructed every pair's mapping, checked all 45 positions and verified no duplicate pairs. I independently recounted the 2,850 distinct scores for each prose collection by encoding five letters as a base-26 integer and summing a dense signature histogram.
- In the [controls](../src/evidence.cpp), `balanced` checks whether the given mapping could cycle under arbitrary rearrangement. `separate_pools` allows different sign inventories for a letter. `separate_orders` shares the inventory but allows the order to change. The last four columns count zero, one, two or at least three broken transitions in a common order. The solved controls use every pair of non-overlapping windows in the first 390 Z408 signs and all 340 Z340 signs. Each occurrence is counted, including repeated texts.
- The [short-side check](../src/short.cpp) first counts perfect rotations with freely sized groups, alone and with the other message projected onto them. The last four columns refer to the given historical profile for Z13 alone. Inputs exceeding a capacity have no feasible rotation even with broken transitions, so they appear in none of these four columns.
