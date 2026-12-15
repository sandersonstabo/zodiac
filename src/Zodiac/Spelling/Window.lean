import Zodiac.Spelling.Example
import Zodiac.Spelling.Completion

namespace Zodiac.Spelling.Example

open Rotation Clues

theorem none {k : Key Char} {m : Mask} (h : mismatches k m = 0) : Matches k m := by
  induction m with
  | nil => simp [Matches]
  | cons a t ih =>
    by_cases e : k a.1 = a.2
    · simp [mismatches,e] at h
      exact List.forall_mem_cons.mpr ⟨e,ih h⟩
    simp [mismatches,e] at h

theorem drop {k : Key Char} {m : Mask} (h : mismatches k m ≤ 1) :
    ∃ i ∈ List.range (m.length+1), Matches k (m.eraseIdx i) := by
  induction m with
  | nil => exact ⟨0,by simp,by simp [Matches]⟩
  | cons a t ih =>
    by_cases e : k a.1 = a.2
    · have small : mismatches k t ≤ 1 := by simpa [mismatches,e] using h
      obtain ⟨i,hi,ok⟩ := ih small
      refine ⟨i+1,by simpa using hi,?_⟩
      rw [List.eraseIdx_cons_succ]
      exact List.forall_mem_cons.mpr ⟨e,ok⟩
    have z : mismatches k t = 0 := by
      simp only [mismatches,List.map_cons,List.sum_cons,ite_eq_right e] at h ⊢
      omega
    exact ⟨0,by simp,none z⟩

instance (m : Mask) : Decidable (Coherent m) := by unfold Coherent; infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def evidence (w : Word) (i : Nat) := (z13.zip w).eraseIdx i

theorem two : ∀ w ∈ windows, ∀ i ∈ List.range ((z13.zip w).length+1),
    Coherent (evidence w i) → w = source ∧
      (z13.zip printed ⊆ evidence w i ∨ z13.zip other ⊆ evidence w i) := by decide +kernel

theorem short {k : Key Char} {w : Word} (hw : w ∈ windows) (h : mismatches k (z13.zip w) ≤ 1) :
    w = source ∧ (z13.map k = printed ∨ z13.map k = other) := by
  obtain ⟨i,hi,ok⟩ := drop h
  obtain ⟨eq,sub⟩ := two w hw i hi (consistent ok)
  refine ⟨eq,?_⟩
  rcases sub with sub | sub
  · exact .inl ((matched _ _ _ (by decide +kernel)).mpr (fun q hq => ok q (sub hq)))
  exact .inr ((matched _ _ _ (by decide +kernel)).mpr (fun q hq => ok q (sub hq)))

end Zodiac.Spelling.Example
