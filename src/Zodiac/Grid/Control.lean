import Zodiac.Grid.Product
import Zodiac.Multiplicity.Bound

namespace Zodiac.Grid

open Rotation Catalog Partial Multiplicity Clues Spelling.Example

def fixedSigns := frozen target.mask

def reference (i : Char) := ((z13.zip printed ++ target.mask).lookup i).getD ' '

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

theorem assigned : z13.map reference = printed ∧ Matches reference target.mask := by
  unfold Matches
  decide +kernel

theorem fixed : Fixed fixedSigns reference := by
  unfold Fixed Upper
  decide +kernel

theorem agree_iff (l : Key Char) : (∀ i ∈ fixedSigns, l i = reference i) ↔
    z13.map l = printed ∧ Matches l target.mask := by
  constructor
  · intro same
    refine ⟨(List.map_congr_left fun i hi => same i (List.mem_append_left _ hi)).trans assigned.1,?_⟩
    intro p hp
    exact (same p.1 (List.mem_append_right _ (List.mem_map_of_mem hp))).trans (assigned.2 _ hp)
  rintro ⟨text,placed⟩ i hi
  rcases List.mem_append.mp hi with old | pinned
  · exact List.map_inj_left.mp (text.trans assigned.1.symm) i old
  obtain ⟨v,hv⟩ := sign_iff.mp pinned
  exact (placed _ hv).trans (assigned.2 _ hv).symm

theorem exactCount : total fixedSigns reference = 139793288198256000 := by decide +kernel

theorem coffee : Coffee := by
  have count := (product fixedSigns reference fixed).2
  rw [exactCount] at count
  apply count.transport
  intro w
  simp only [Answers,Completes,agree_iff,Output,and_assoc]

end Zodiac.Grid
