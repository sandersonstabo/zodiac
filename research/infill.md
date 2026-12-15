# Can a model recover a passage from its visible letters?

**The neural model got 6,008 of 8,651 hidden letters right in isolation. It got zero of the 668 entire 32-letter cipher passages right in search.** Every search began with actual letters from solved text. The three first-place recoveries in unrelated held-out Brown passages of the same length show that the task occasionally works.

The [plan](infill-plan.md) fixes the masks, order, priors and comparison. The 13-letter mask hides eight positions. The 32-letter masks leave 8,651 gaps across 668 windows. The positions come from a proposed [reading](sign-errors.md), but the solved targets use only the pattern of known positions. No characters, forced names or cycles transfer from the proposal. Overlapping windows are correlated.

## Giving progressively more information

Each cell gives the percentage ranked first with all gaps open, with earlier true answers revealed in the fixed order, and with only that one letter hidden. Each triplet concerns the same letters. The last two columns use actual guesses. A list contains at most 32 complete texts. The [count](results/infill/counts.tsv) and [neural](results/infill/infill.tsv) tables give all top-five counts and log losses by source.

| Size | Model | All open | Earlier true | One gap | Whole first | Whole in list |
|---|---|---:|---:|---:|---:|---:|
| 13 | Local | 22.10 | 46.51 | 68.89 | 1 | 10 |
| 13 | Local with writer | 22.56 | 46.69 | 69.02 | 1 | 19 |
| 13 | Network | 24.42 | 44.21 | 66.77 | 3 | 15 |
| 13 | Network with writer ratio | 22.96 | 38.05 | 26.33 | 3 | 15 |
| 32 | Local | 25.87 | 48.04 | 70.28 | 0 | 2 |
| 32 | Local with writer | 26.36 | 48.82 | 70.50 | 0 | 1 |
| 32 | Network | 30.97 | 50.01 | 69.45 | 0 | 3 |
| 32 | Network with writer ratio | 25.68 | 28.42 | 20.49 | 0 | 0 |

Unconditional frequencies reached 12.87% at 13 letters and 12.81% at 32. The opposite solution mixed into the writer model had 0 firsts in all 668 long trials under both methods. The general network's best completions got 28.71% of long hidden letters right. Its lists carried about 0.87% of the total predictive mass on average. The model put many incompatible strings in contention even with so much known.

Every first-place recovery in the [local](results/infill/counts-beam.tsv) and [network](results/infill/infill-beam.tsv) searches was checked again by keeping every partial answer that could still reach its score. All 30 survived at rank one, counting model and source separately. See the [local](results/infill/counts-frontier.tsv) and [network](results/infill/infill-frontier.tsv) checks. All five distinct [solved-cipher strings](results/infill/recovered.tsv) recovered by any method occur verbatim in training books. The controls do not establish generalization to unseen messages.

## Looking for a reading

The [local](results/infill/counts-target.tsv) and [network](results/infill/infill-target.tsv) trials cover the 19 four-correction placements. Widening the network search from 32 to 512 changed 13 of 19 winners under the key restriction and 14 of 19 with the sign inventory also fixed. Adding the writer ratio changed these counts to 14 and 15. No constrained winner passed the discarded-score bound at width 512. One general network result and three general local results passed it with all letters allowed. Scores at different placements condition on different known material.

For the local model it was possible to recover [the exact maxima](components.md) under the mathematical decomposition. Those results supersede the limited search for that score. The network observes the full partial text, so the same shortcut has no demonstrated guarantee there.

## Reproduction and correction

The initial Python selection of 1969 material admitted two solution transcripts dated with the original cipher. The replacement explicitly selects seven letters comprising 7,362 normalized characters. The saved evaluations here use the corrected input. All general rows remained identical. See the [separate investigation](blend.md) of the ratio calculation.

The [training log](results/infill/train.tsv) records 50,000 CPU steps at width 96 with nine layers reading offset characters from both directions. The last validation loss was the lowest at 1.9708407. The stored local checkpoint has SHA-256 `942772a280a7d8faf5dc7a0100a3eb38ad50ecc6bfee5267f87706ec4e621285`. The local environment uses NumPy 2.5.4 and CPU PyTorch 2.15.0. Reproducing the score tables with this checkpoint avoids potential differences in retraining on other hardware.

```bash
d=build/outputs/infill
python -m src.infill.context build/frequencies build/inputs "$d"
python -m src.infill.train build/inputs "$d/general.pt" > "$d/train.tsv"
for name in counts infill
do
    flags=()
    if [ "$name" = infill ]
    then
        flags=(--model "$d/general.pt")
    fi
    python -m src.infill.evaluate build/inputs "$d" "${flags[@]}" > "$d/$name.tsv"
    python -m src.infill.search build/inputs "$d" "${flags[@]}" > "$d/$name-beam.tsv"
    python -m src.infill.frontier build/inputs "$d" "$d/$name-beam.tsv" "${flags[@]}" > "$d/$name-frontier.tsv"
    python -m src.infill.target "$d" "${flags[@]}" > "$d/$name-target.tsv"
done
```

The [Lean search results](../src/Zodiac/Search/Statements.lean) are model-independent probability inequalities. They do not formalize the learned parameters, floating-point evaluations or historical premises.
