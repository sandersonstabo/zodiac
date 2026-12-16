import Zodiac.Covering.Examples

namespace Zodiac.Covering

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

theorem independent : ∀ p ∈ spots, (supported p).length ≤ 1 := by decide +kernel

theorem limitLength (ps : List Spot) (sub : ps ⊆ spots) :
    (ps.flatMap supported).length ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have a := independent p (sub (by simp))
    have b := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem minimal : Minimal := by
  intro ps h
  have includeAll : examples ⊆ ps.flatMap supported := by
    intro t ht
    obtain ⟨mem,yes⟩ := certified (List.all_eq_true.mp separate.2.2 _ ht)
    obtain ⟨p,hp,ok⟩ := h.2 _ ⟨_,mem,yes⟩
    exact List.mem_flatMap.mpr ⟨p,hp,recorded ht ok⟩
  have lower := separate.2.1.length_le_of_subset includeAll
  rw [separate.1] at lower
  exact Nat.le_trans lower (limitLength ps h.1)

end Zodiac.Covering
