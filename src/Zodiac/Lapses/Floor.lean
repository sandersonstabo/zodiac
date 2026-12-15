import Zodiac.Lapses.Other
import Zodiac.Lapses.Penalty

namespace Zodiac.Lapses

def rowMin (xs : List Char) : List Char → Nat
  | [] => xs.length
  | x :: ys => min (lost xs x) (rowMin xs ys)

theorem row_bound (xs : List Char) (x : Char) : rowMin xs xs ≤ lost xs x := by
  by_cases h : x ∈ xs
  · suffices ∀ ys, x ∈ ys → rowMin xs ys ≤ lost xs x from this xs h
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih =>
      intro ha
      rcases List.mem_cons.mp ha with rfl|g
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih g)
  · have eq : lost xs x = xs.length := by
      apply List.countP_eq_length.mpr
      intro a g
      exact bne_iff_ne.mpr fun e => h (e ▸ g)
    rw [eq]
    suffices ∀ ys, rowMin xs ys ≤ xs.length from this xs
    intro ys
    induction ys with
    | nil => exact Nat.le_refl _
    | cons a ys ih => exact Nat.le_trans (Nat.min_le_right _ _) ih

def tight (m : Mask) := measure fun l i => rowMin (lane l m i) (lane l m i)

theorem tight_bound (m : Mask) (c : Schedule) : tight m ≤ cost m c := by
  unfold cost tight measure
  apply sum_mono
  intro l
  apply sum_mono
  intro i
  exact row_bound _ _

def required (n : Nat) :=
  match n with
  | 0 => 50
  | 1 => 36
  | 2 => 29
  | 3 => 23
  | _ => 16

def allowance (m : Mask) : Nat :=
  if moves m ≤ 2 then tight m else bound m

def smallCheck (m : Mask) : Bool :=
  if moves m < 4 then
    let b := allowance m + 12
    decide (required (moves m) ≤ b) &&
    (moves m != 0 || m == 0) &&
    (moves m != 1 || m == 2 || decide (36 < b)) &&
    (moves m != 2 || m == 34 || decide (29 < b))
  else moves m != 4 || !eligible m || m == 43

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem checked : ∀ m : Mask, smallCheck m = true := by decide +kernel

theorem guarantee (m : Mask) (c : Schedule) (h : legal c) :
    required (moves m) ≤ complete m c ∧
    (moves m = 0 → m = 0) ∧
    (moves m = 1 → complete m c = 36 → m = 2) ∧
    (moves m = 2 → complete m c = 29 → m = 34) ∧
    (moves m = 4 → complete m c = 16 → m = 43) := by
  have a := checked m
  have b := remainingBound h
  have d : allowance m ≤ cost m c := by
    unfold allowance
    split
    · exact tight_bound m c
    · exact bound_valid m c
  have k : allowance m + 12 ≤ complete m c := Nat.add_le_add d b
  have base := fullMinimum.2.2.2.2.1 m c h
  have winner : complete m c = 16 → eligible m = true :=
    fun e => (fullMinimum.2.2.2.2.2 m).mp ⟨c,h,e⟩
  by_cases g : moves m < 4
  · simp [smallCheck,g] at a
    grind
  · have eq : required (moves m) = 16 := by unfold required; split <;> omega
    simp [smallCheck,g] at a
    grind

end Zodiac.Lapses
