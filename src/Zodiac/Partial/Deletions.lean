import Zodiac.Partial.Statements

namespace Zodiac.Partial

open Clues

def right (k : Key Char) (p : Mark) := decide (k p.1 = p.2)

theorem partition (k : Key Char) (m : Mask) :
    mismatches k m + (m.filter (right k)).length = m.length := by
  induction m with
  | nil => rfl
  | cons p ps ih =>
    by_cases hit : k p.1 = p.2 <;>
      simp [mismatches,right,hit] at ih ⊢ <;> omega

theorem deletions : Deletions := by
  intro k m n
  have count := partition k m
  constructor
  · intro bound
    have sub := List.take_sublist (m.length - n) (m.filter (right k))
    refine ⟨_,sub.trans List.filter_sublist,?_,?_⟩
    · rw [List.length_take]
      omega
    · intro p hp
      simpa [right] using (List.mem_filter.mp (sub.subset hp)).2
  · rintro ⟨s,sub,size,agree⟩
    have unchanged : s.filter (right k) = s := List.filter_eq_self.mpr
      (fun p hp => decide_eq_true (agree p hp))
    have bound := (sub.filter (right k)).length_le
    rw [unchanged,size] at bound
    omega

end Zodiac.Partial
