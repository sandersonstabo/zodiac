import Zodiac.Repairs.Attach

namespace Zodiac.Repairs

open Rotation Clues Interior Partial

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem order : ∀ m ∈ options, values m = radians ++ inches ∨ values m = inches ++ radians := by
  decide +kernel

theorem dimension {m : Mask} (hm : m ∈ options) (xs : Word) :
    total xs = (m.filter (fun p => xs.contains p.2)).length := by
  have eq : (radians ++ inches).Perm (values m) := by
    rcases order m hm with h | h
    · rw [h]
    rw [h]
    exact List.perm_append_comm
  have count := (eq.filter (fun a => xs.contains a)).length_eq
  simpa [values,List.filter_map,Function.comp_def,total] using count

theorem noCircle {k j : Key Char} (hj : Completion k j) (s : Char) (hs : s ∈ z32) :
    j s ≠ k '0' := by
  intro e
  have same := isolatedCircle j hj.1 s (List.mem_append_right _ hs)
    (e.trans (hj.2 '0' (by decide +kernel)).symm)
  exact (by decide +kernel : '0' ∉ z32) (same ▸ hs)

theorem failures (j : Key Char) (m : Mask) (xs : Word)
    (bad : ∀ q ∈ m, q.2 ∈ xs → j q.1 ≠ q.2) :
    (m.filter (fun q => xs.contains q.2)).length ≤ mismatches j m := by
  induction m with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    have sub := ih (fun t h => bad t (List.mem_cons_of_mem _ h))
    have forced := bad q (by simp)
    by_cases h : q.2 ∈ xs
    · simp [h,mismatches,forced h] at sub ⊢
      omega
    simp [h,mismatches] at sub ⊢
    omega

theorem cost (j : Key Char) (m : Mask) (xs : Word)
    (exactly : ∀ q ∈ m, j q.1 = q.2 ↔ q.2 ∉ xs) :
    mismatches j m = (m.filter (fun q => xs.contains q.2)).length := by
  induction m with
  | nil => rfl
  | cons q qs ih =>
    have sub := ih (fun t h => exactly t (List.mem_cons_of_mem _ h))
    have forced := exactly q (by simp)
    by_cases h : q.2 ∈ xs <;> simp [h,mismatches,forced] at sub ⊢ <;> omega

theorem lower {k j : Key Char} (hj : Completion k j) (m : Mask) (hm : m ∈ options) :
    floor k ≤ mismatches j m := by
  rw [floor,dimension hm]
  apply failures
  intro q hq h
  have eq := List.mem_singleton.mp h
  rw [eq]
  exact noCircle hj q.1 (Interior.inside m hm q hq)

theorem upper {k : Key Char} (ext : Extendable k) :
    ∃ j, Completion k j ∧ ∃ m ∈ options, mismatches j m = ceiling k := by
  obtain ⟨j,extra,p,_,hm,exactly⟩ := build ext
  refine ⟨j,extra,p.mask,hm,?_⟩
  rw [ceiling,dimension hm]
  exact cost _ _ _ exactly

end Zodiac.Repairs
