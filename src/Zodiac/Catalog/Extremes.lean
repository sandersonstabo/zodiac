import Zodiac.Catalog.Cover

namespace Zodiac.Catalog

open Rotation

set_option maxRecDepth 12000
set_option maxHeartbeats 24000000

theorem incomparable : cycles.Nodup ∧ ∀ c ∈ cycles, c ⊆ glyphs ∧
    ∀ d ∈ cycles, c ⊆ d → d = c := by decide +kernel

theorem facets : Facets := by
  refine ⟨incomparable.1,?_⟩
  intro c hc
  obtain ⟨subset,largest⟩ := incomparable.2 c hc
  refine ⟨(witnessed c hc).1,subset,Inside.allowed ⟨c,hc,List.Subset.refl _⟩,?_⟩
  intro d hd valid sub
  obtain ⟨t,ht,st⟩ := valid.clear.inside hd
  rwa [← largest t ht (sub.trans st)]

theorem reductions : forbidden.Nodup ∧ ∀ e ∈ forbidden,
    e.Nodup ∧ e ⊆ glyphs ∧ ∀ i ∈ e, Inside (e.erase i) := by decide +kernel

theorem minimal : Minimal := by
  refine ⟨reductions.1,?_⟩
  intro e he
  obtain ⟨nd,sub,small⟩ := reductions.2 e he
  refine ⟨nd,sub,contradiction (forbiddenFails e he),?_⟩
  intro s contained missing
  apply Classical.byContradiction
  intro bad
  apply missing
  intro i hi
  apply Classical.byContradiction
  intro absent
  apply bad
  apply (small i hi).allowed.subset
  intro j hj
  have different : j ≠ i := fun same => absent (same ▸ hj)
  exact (List.mem_erase_of_ne different).mpr (contained hj)

end Zodiac.Catalog
