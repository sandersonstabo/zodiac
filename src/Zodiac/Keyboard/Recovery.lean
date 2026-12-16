import Zodiac.Keyboard.Matching

namespace Zodiac.Keyboard

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

variable {α β : Type} {n j m : Nat} {xs : List α} {ys : List β}

theorem single (v w : Nat) {l : List Nat} (nd : l.Nodup) (m : v ∈ l) :
    total l (fun a => if v = a then w else 0) = w := by
  induction l with
  | nil => simp at m
  | cons a l ih =>
    obtain ⟨na,rest⟩ := List.nodup_cons.mp nd
    rw [head]
    rcases List.mem_cons.mp m with e | h
    · rw [ite_eq_left e]
      subst a
      have q : total l (fun b => if v = b then w else 0) = 0 := by
        refine Eq.trans (replace (g := fun _ => 0) ?_) (zero _)
        intro b mb
        exact ite_eq_right (by rintro rfl; exact na mb)
      rw [q,Nat.add_zero]
    rw [ite_eq_right (by rintro rfl; exact na h),ih rest h,Nat.zero_add]

theorem cap {rs : Board α} (p : List α) : score rs p ≤ rs.length := by
  induction rs generalizing p with
  | nil => cases p <;> exact Nat.le_refl _
  | cons r rs ih =>
    cases p with
    | nil => exact Nat.zero_le _
    | cons a p =>
      have t := ih p
      cases e : r a <;> simp [score,e] <;> omega

theorem moments : Moments := by
  intro _ _ rs us nd eq i
  rw [← matching nd rfl eq]
  unfold histogram moment
  simp only [← mul]
  rw [swap]
  apply replace
  intro p _
  refine Eq.trans ?_ (single (score rs p) _ List.nodup_range (List.mem_range.mpr (Nat.lt_succ_of_le (cap p))))
  apply replace
  intro h _
  split
  · next e => rw [e,Nat.mul_one]
  · rw [Nat.mul_zero]

theorem recovery : Recovery := by
  intro _ _ rs us nd eq i hi
  have nonzero (h : Nat) :
      choose h i * histogram rs us h = (if i = h then histogram rs us i else 0) +
        (if i < h then choose h i * histogram rs us h else 0) := by
    by_cases e : i = h
    · subst h
      simp [diagonal]
    by_cases l : i < h
    · simp [l,e]
    simp [l,e,tooHigh (show h < i by omega)]
  have m := moments rs us nd eq i
  rw [replace (fun h _ => nonzero h)] at m
  rw [add,single _ _ List.nodup_range (List.mem_range.mpr (Nat.lt_succ_of_le hi))] at m
  omega

end Zodiac.Keyboard
