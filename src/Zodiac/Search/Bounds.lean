import Zodiac.Search.Statements

namespace Zodiac.Search

open Linkage

variable {α : Type} {f : α → Nat → Rat} {kept : α → Nat → Prop}

theorem nonnegative (ok : Admissible f) (x : α) (n : Nat) : 0 ≤ product f x n := by
  induction n with
  | zero => rw [product]; decide
  | succ n ih =>
    rw [product]
    have h := ok x n
    exact Rat.mul_nonneg ih h.1

theorem decreasing (ok : Admissible f) (x : α) (n : Nat) : product f x (n+1) ≤ product f x n := by
  rw [product]
  have h := ok x n
  have g := nonnegative ok x n
  simpa using Rat.mul_le_mul_of_nonneg_left h.2 g

theorem outside {depth : Nat} {b : Rat} (ok : Admissible f) (steps : Pruning f kept depth b)
    (x : α) (n : Nat) (le : n ≤ depth) (out : ¬kept x n) : product f x n ≤ b := by
  induction n with
  | zero => exact False.elim (out (steps.1 x))
  | succ n ih =>
    by_cases h : kept x n
    · exact steps.2 x n le h out
    · exact Rat.le_trans (decreasing ok x n) (ih (by omega) h)

theorem global : Global := by
  intro α f kept depth bound winner ok steps _ strict best x
  by_cases h : kept x depth
  · exact ⟨best x h, fun _ => h⟩
  · have bad := outside ok steps x depth (Nat.le_refl _) h
    grind

theorem countBound (pruned : List α) (p : α → Rat) (cut : Rat) (pos : ∀ w ∈ pruned, 0 ≤ p w) :
    (↑(pruned.countP (fun w => decide (cut ≤ p w))) : Rat) * cut ≤ total pruned p := by
  induction pruned with
  | nil => simp [total]
  | cons x xs ih =>
    have tail := ih (fun w h => pos w (List.mem_cons_of_mem x h))
    have first := pos x List.mem_cons_self
    simp only [List.countP_cons,decide_eq_true_eq,total,List.map_cons,List.sum_cons] at tail ⊢
    split <;> grind

theorem missingMass : MissingMass := by
  intro α remaining pruned p cut pos sum
  have sum' : total remaining p + total pruned p = 1 := by
    simpa [total,List.map_append,List.sum_append] using sum
  have h := countBound pruned p cut pos
  grind

end Zodiac.Search
