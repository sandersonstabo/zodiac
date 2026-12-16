import Zodiac.Boxes.Statements

namespace Zodiac.Boxes

open Spacing

theorem letter (t : Cell) (h : t.2.Nodup) :
    weight t = if t.1 ∈ t.2 then ⟨1,t.2.length-1⟩ else ⟨0,t.2.length⟩ := by
  rw [weight,← h.erase_eq_filter t.1]
  split
  · rename_i present
    rw [List.length_erase_of_mem present]
  rename_i absent
  rw [List.erase_of_not_mem absent]

theorem emission : Emission := by
  intro xs valid
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    have rest := ih (by intro s hs; exact valid s (by simp [hs]))
    have cell := letter t (valid t (by simp))
    change append (weight t) (ways ts) = _
    rw [rest,cell]
    unfold predicted
    cases hm : misses ts with
    | nil => by_cases h : t.1 ∈ t.2 <;> simp [misses,h,hm,extra,append,Nat.add_comm]
    | cons n ns =>
      cases ns <;> by_cases h : t.1 ∈ t.2 <;> simp [misses,h,hm,append]

end Zodiac.Boxes
