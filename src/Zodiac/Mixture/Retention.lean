import Zodiac.Mixture.Bayes

namespace Zodiac.Mixture

open Search

variable {α : Type} {a b : Model α}

theorem convex (ha : Admissible a) (hb : Admissible b) : Admissible (average a b) := by
  intro w n
  have x := ha w n
  have y := hb w n
  exact scale (by decide) (by grind) (by grind)

theorem liftBound (ha : Admissible a)
    (h : ∀ w n, a w n ≤ 2 * b w n) (w : α) (n : Nat) :
    product a w n ≤ 2^n * product b w n := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product,product,Rat.pow_succ]
    have step := Rat.mul_le_mul_of_nonneg_right ih (ha w n).1
    have pos := Rat.le_trans (nonnegative ha w n) ih
    have mult := Rat.mul_le_mul_of_nonneg_left (h w n) pos
    have bound := Rat.le_trans step mult
    have eq : 2^n * product b w n * (2 * b w n) = 2^n * 2 * (product b w n * b w n) := by
      grind
    exact eq ▸ bound

theorem retention : Retention := by
  intro α a b ha hb
  have h := convex ha hb
  refine ⟨h,?_⟩
  intro w n
  rw [(bayes a b ha hb).2 w n,path,twice]
  have posA := nonnegative ha w n
  have posB := nonnegative hb w n
  refine ⟨by grind,by grind,liftBound ha ?_ w n,liftBound hb ?_ w n⟩
  · intro x i
    rw [average,twice]
    have := hb x i
    grind
  intro x i
  rw [average,twice]
  have := ha x i
  grind

end Zodiac.Mixture
