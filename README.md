# Zodiac Cipher Research Archive

A formal mathematical and computational investigation into the four Zodiac Killer cryptograms (Z408, Z340, Z13, and Z32), combining **Lean 4** proofs with **C++20** and **Python** search and control experiments.

**Bottom line:** Neither Z13 nor Z32 is solved here, and this repository makes no claim about plaintext intent, authorship, or physical locations. It is left public as a reproducible archive of verified theorems, negative results, controls, and open threads for anyone who wants to continue the work.

---

## Status at a glance

- **Lean 4 (`v4.37.0`):** 949 `.lean` files across 104 modules under [`src/Zodiac/`](src/Zodiac/), with kernel-checked proofs audited to use only standard axioms (`propext`, `Quot.sound`, `Classical.choice`). See [`research/proofs.md`](research/proofs.md).
- **Research notes:** 130 pre-registered/working plans (`research/*-plan.md`) and 119 result notes (`research/*.md`), backed by TSV outputs in [`research/results/`](research/results/).
- **Code:** C++20 (CMake, OpenMP, AVX-512 with scalar fallback) and Python scripts under [`src/`](src/), with tests under [`tests/`](tests/).

---

## What progress has been made

### 1. Corpus, shared keys, and rotation model
- **Transcriptions and keys:** Normalized raw grids and solved readings for Z408 and Z340, plus the Z340 reading route and documented spelling hypotheses. See [`data/sources.md`](data/sources.md).
- **Shared-key baseline ([`research/shared-traits.md`](research/shared-traits.md)):** Of 47 symbols shared between Z408 and Z340, 42 change letters. The 5 matches (`P→I`, `k→I`, `N→E`, `D→N`, `l→A`) have an exact permutation p-value of **12.05%** (expected 2.64), giving little evidence of full key copying.
- **Rotation extension ([`research/proofs.md`](research/proofs.md)):** Under a strict cyclic rotation model (each plaintext letter maps to a cycle of distinct signs, independent starting phase per message), Lean proves exact minimum new-letter costs from Z13 to Z32 and enumerates all **230 surviving Z13 equality patterns** (25 of 255 fail extension). Any valid completion needs 1 to 3 new letters; 6 letters suffice for some keys and are necessary for every key, while 9 suffice for every surviving grouping.
- **Z408 lapses and cycles:** Classified all seven minimum-error decisions for the first 272 signs of Z408 and proved the penalty trade-offs and four scheduled signs common to all seven fits.

### 2. Emission, spacing, and unit-word analyses
- **Common-key emission ([`research/emission.md`](research/emission.md)):** The clearest signal favors reading Z13 and Z32 as printed; probability under a shared key vs separate keys is roughly 2× in the first three-letter language models (modest evidence, not a decryption).
- **Movable unit words (`INCHES`, `RADIANS`, singular forms):** Proved exact covering bounds (22 of 420 placements cover all short readings; 172,800 minimal covers; 23,023,311,208 distinct short texts in the union) and classified all 26 single-substitution and single-omission sites in the 13 unit letters.
- **Singular grammar ([`research/grammar.md`](research/grammar.md)):** Under strict joint inventories in printed order, exactly one pair of complete terms fits: `ONE INCH AND A RADIAN` at Z32 positions 9 to 25 (leaving at least 1,127,579,760 complete text pairs).
- **Two-edit paths around `IAMNOTONLYMAN`:** Classified all compatible two-edit paths (substitution, insertion, deletion, adjacent swap) and proved sharp cyclic skip lower bounds over number tokens.
- **Repaired-sign tests ([`research/copied-sign.md`](research/copied-sign.md), [`research/sign-errors.md`](research/sign-errors.md)):** Enumerated what single sign errors force under strict rotations (e.g., removing the first `O` in Z32 admits `THIRTY TWO RADIANS AND A QUARTER INCH`, with weak Z13 language support).

### 3. Transferring the Z340 ending to Z13 and Z32
- **17+15 postscript impossibility ([`research/flips.md`](research/flips.md)):** Lean proves the proposed 17-letter opening + 15-letter ending split is **impossible** under Z340's word reversals and under all 561 two-cell omissions, **even without any rotation requirement**, using only the `C` and `9` pairs.
- **Full-phrase transfer ([`research/transfer.md`](research/transfer.md)):** Transferring Z340's last 34 cells (minus any 2 cells, giving 42 distinct Y orders) against 138 angle/distance wordings per unit with 1 letter edit and strict rotations leaves **one** survivor:
  - `SEVENCYFOURINCHESANDEIGHTRADIANS` (2,200 alphabetic Z13 completions; 1,440 with distinct letters), only when two cells are omitted from the first four (`LIFE`).
- **Independent controls ([`research/transfer-controls.md`](research/transfer-controls.md)):** A unique survivor occurs in **16.5%** of random shared-sign placements (1,302,590 of 7,893,600). The implied Z13 patterns score poorly on held-out language tests (12/120 to 32/120, zero literal parses). This is a useful solver benchmark, not a reading of either cipher.
- **Sign-level repair classification:** Lean proofs (`src/Zodiac/Correction/`) prove that every sign repair in the transferred Z340 ending affects an `O`, and C++/Python cross-checks (`research/results/runs/transferred/control.tsv`) evaluate all 84 six-of-nine reversal templates.

### 4. Latest thread: All 512 reversal templates (`Edges`)
- **Plan ([`research/edge-plan.md`](research/edge-plan.md)):** Predicted that the four one-edit readings plus the `SEVENCY...` spelling follow a three-flag rule (`LIFE` reversed, `PARADICE` reversed, `DEATH` forward) across all 512 word-direction choices.
- **Results ([`research/results/runs/edges/flags.tsv`](research/results/runs/edges/flags.tsv), [`gaps.tsv`](research/results/runs/edges/gaps.tsv)):**
  - All four one-edit readings (`plus`, `four`, `reduced`, `ninety`) match **64/512** exactly under both Y-only and joint X+Y rotations.
  - Without rotations (substitution only), the rule fails (80/512 for `plus`/`four`/`ninety`, 144/512 for `reduced`), showing rotations cause the lock-in.
  - The literal `spelling` (`SEVENCY...`) fails the 3-flag prediction: only **16/512** pass, because `WILL` and `EASY` must also stay forward.
- **Lean formalization ([`src/Zodiac/Edges/`](src/Zodiac/Edges/)):** 15 Lean modules formalize the classification (`classification`, `characterization`, `counts`). **Not yet wired into `src/Zodiac.lean` or `tests/Zodiac.lean`.**

---

## Where to pick up

If you want to continue from here, these are the immediate open items:

1. **Wire up and audit `src/Zodiac/Edges/`:** Add its modules to [`src/Zodiac.lean`](src/Zodiac.lean) and [`tests/Zodiac.lean`](tests/Zodiac.lean), then run `lake build`, `lake env lean -DwarningAsError=true tests/Zodiac.lean`, and `lake check --paranoid --json`.
2. **Write up the most recent completed runs whose plans lack a matching `<stem>.md`:**
   - [`research/edge-plan.md`](research/edge-plan.md) (computed in `research/results/runs/edges/`, Lean proof in `src/Zodiac/Edges/`)
   - [`research/sites-control-plan.md`](research/sites-control-plan.md) (`research/results/runs/transferred/control.tsv`)
   - [`research/transferred-errors-plan.md`](research/transferred-errors-plan.md) (`src/Zodiac/Correction/`, `research/results/runs/transferred/`)
   - [`research/grammar-edits-plan.md`](research/grammar-edits-plan.md) (alongside [`research/grammar.md`](research/grammar.md))
3. **Review and summarize the final batch of emission and runs scripts/data** added from 2026-12-16 (`src/emission/{gaps,local,neighbor,orderings,runs}.py`, `src/runs/{connected,variants}.py`, `research/results/emission/`).
4. **Test beyond strict cycles:** Both solved ciphers contain departures from perfect cycling. Most negative results under strict rotations are diagnostics of that assumption, whereas the C/9 proofs in [`research/flips.md`](research/flips.md) hold even without rotations.

---

## Repository layout

- `data/`: Cipher transcriptions (`raw/`), solved keys and routes (`solutions/`), vocabularies (`vocabulary/`), and provenance notes (`data/sources.md`).
- `research/`: Plans (`*-plan.md`), result writeups (`*.md`), symbol table (`symbols.tsv`), and generated TSV outputs (`results/`).
- `src/Zodiac/`: Lean 4 proof modules (imported via `src/Zodiac.lean`).
- `src/`: C++20 and Python analysis tools organized by topic (`attestation`, `emission`, `runs`, `fills`, `infill`, `spacing`, `intervals`, `rotation`, `reversal`, `short`, etc.).
- `tests/`: Lean axiom audit (`tests/Zodiac.lean`), C++ tests, and Python unit tests.

---

## Reproducing and verifying

### Lean 4 proofs
Install the toolchain version in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.37.0`), then run from the repo root:

```sh
lake build
lake env lean -DwarningAsError=true tests/Zodiac.lean
lake check --paranoid --json
```

No external computation or compiler result is imported as a proof. Finite certificates reduce inside Lean's kernel.

### C++20 tools
```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build -j
ctest --test-dir build --output-on-failure
```

Individual research notes include the exact `python3 -B ...` and `build/...` commands used to reproduce their tables.
