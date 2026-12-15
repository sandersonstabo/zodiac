import Zodiac.Inventory.Census

namespace Zodiac.Inventory

open Rotation Alphabet

variable {α : Type} [DecidableEq α] {m : Nat}

theorem without_duplicates (xs : List α) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a :: ys =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, without_duplicates _⟩
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def unused (k : Key (Fin m)) :=
  (List.finRange m).filter fun a => !(old.map k).contains a

theorem remaining (k : Key (Fin m)) : (pattern k).length + (unused k).length = m := by
  let used := (old.map k).eraseDups
  let alive := fun b => (old.map k).contains b
  let present := (List.finRange m).filter alive
  have eq : used.length = present.length := by
    have left : used ⊆ present := by
      intro b hb
      exact List.mem_filter.mpr ⟨List.mem_finRange b, List.contains_iff_mem.mpr
        (List.mem_eraseDups.mp hb)⟩
    have right : present ⊆ used := by
      intro b hb
      exact List.mem_eraseDups.mpr (List.contains_iff_mem.mp (List.mem_filter.mp hb).2)
    exact Nat.le_antisymm ((without_duplicates _).length_le_of_subset left)
      (((List.nodup_finRange m).sublist List.filter_sublist).length_le_of_subset right)
  have partition : present.length + (unused k).length = m :=
    (split_length _ alive).trans List.length_finRange
  rw [← eq] at partition
  unfold pattern
  rw [List.length_map]
  exact partition

theorem unused_iff (k : Key (Fin m)) (a : Fin m) : a ∈ unused k ↔ Fresh k a := by
  simp [unused, Fresh, List.mem_finRange]

theorem capacity (k : Key (Fin m)) :
    Extendable k ↔ Solo k ∧ ObeysTriples k ∧ (pattern k).length + required k ≤ m := by
  have size := remaining k
  constructor
  · intro h
    obtain ⟨s,t⟩ := necessary h
    obtain ⟨other, same, valid⟩ := h
    have check : Completion k other (unused k) := by
      refine ⟨same, valid, ?_⟩
      intro c _
      by_cases seen : other c ∈ z13.map k
      · exact .inl seen
      · exact .inr ((unused_iff k _).mpr (by simpa [Fresh, old] using seen))
    have le := lower check
    exact ⟨s,t,by omega⟩
  · rintro ⟨s,t,room⟩
    obtain ⟨other,_,_,same,valid,_⟩ := upper s t (unused k)
      ((List.nodup_finRange m).sublist List.filter_sublist)
      (fun a ha => (unused_iff k a).mp ha) (by omega)
    exact ⟨other, same, valid⟩

theorem nine (n : 9 ≤ m) (k : Key (Fin m)) :
    Extendable k ↔ Solo k ∧ ObeysTriples k := by
  refine ⟨necessary, ?_⟩
  rintro ⟨s,t⟩
  have ok : pattern k ∈ joint := List.mem_filter.mpr ⟨covers s,compatible.mpr t⟩
  have le := widths _ ok
  rw [costs] at le
  exact (capacity k).mpr ⟨s,t,Nat.le_trans le n⟩

def separate (c : Char) := Fin.ofNat 8 (old.idxOf c)

theorem tightBound : TightBound := by
  refine ⟨nine (Nat.le_refl 9), separate, solo_iff.mpr (by decide +kernel),
    by unfold ObeysTriples; decide +kernel, ?_⟩
  intro h
  have impossible : ¬ ((pattern separate).length + required separate ≤ 8) := by decide +kernel
  exact impossible ((capacity separate).mp h).2.2

end Zodiac.Inventory
