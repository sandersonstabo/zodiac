import Zodiac.Emission.Blocks
import Zodiac.Emission.Counts

namespace Zodiac.Emission

open Distance

theorem uniformWeight : UniformWeight := by
  intro m q flags
  induction flags generalizing m with
  | nil => simp [evolve,falling,innovations]
  | cons t ts ih =>
    cases t <;> simp only [evolve,ih,List.length_cons,innovations,Nat.pow_succ]
    · ac_rfl
    · rw [falling]
      ac_rfl

theorem labelSplit : LabelSplit := by
  intro m q xs ys
  induction xs generalizing m with
  | nil => simp [evolve,innovations]
  | cons t ts ih =>
    cases t <;> simp only [List.cons_append,evolve,innovations,ih,Nat.mul_assoc]
    rw [show m - 1 - innovations ts = m - (innovations ts + 1) by omega]

theorem exchange : Exchange := by
  intro m q e rotations x y
  apply congrArg List.sum
  apply List.map_congr_left
  intro f _
  simp [joint,Nat.mul_comm]

end Zodiac.Emission
