import Zodiac.Ends.Statements

namespace Zodiac.Ends

open Rotation

theorem unweave (a b : Word) (h : b.length ≤ a.length) (k : a.length ≤ b.length+1) :
    halves (alternate a b) = (a,b) := by
  induction a generalizing b with
  | nil =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst b
    rfl
  | cons x xs ih =>
    cases b with
    | nil =>
      have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ k))
      subst xs
      rfl
    | cons y ys =>
      simp only [alternate,halves,ih ys (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ k)]

theorem interleave (xs : Word) : alternate (halves xs).1 (halves xs).2 = xs ∧
    (halves xs).1.length = (xs.length+1)/2 ∧ (halves xs).2.length = xs.length/2 := by
  induction xs using halves.induct with
  | case1 => exact ⟨rfl,rfl,rfl⟩
  | case2 => simp [halves,alternate]
  | case3 a b xs h =>
    obtain ⟨eq,l,r⟩ := h
    simp only [halves,alternate,eq,List.length_cons,l,r,true_and]
    omega

theorem inverse : Inverse := by
  intro xs
  constructor
  · have h : (xs.take (xs.length/2)).length ≤ (xs.reverse.take ((xs.length+1)/2)).length := by
      simp only [List.length_take,List.length_reverse]
      omega
    have k : (xs.reverse.take ((xs.length+1)/2)).length ≤ (xs.take (xs.length/2)).length+1 := by
      simp only [List.length_take,List.length_reverse]
      omega
    rw [undo,weave,unweave _ _ h k]
    simp only [List.take_reverse,List.reverse_reverse]
    rw [show xs.length - (xs.length+1)/2 = xs.length/2 by omega,List.take_append_drop]
  · obtain ⟨h,l,r⟩ := interleave xs
    have len : (undo xs).length = xs.length := by
      rw [undo,List.length_append,List.length_reverse,l,r]
      omega
    rw [weave,len,undo,List.reverse_append,List.reverse_reverse,←l,←r]
    simpa using h

set_option maxRecDepth 16384
set_option maxHeartbeats 15000000
theorem distances : Distances := by
  unfold Distances
  decide +kernel

theorem choices : Choices := by
  unfold Choices
  decide +kernel

end Zodiac.Ends
