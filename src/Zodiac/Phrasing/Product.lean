import Zodiac.Phrasing.Statements

namespace Zodiac.Phrasing

theorem constant (a : Nat) (b : Paths) : (b.map (a * ·)).sum = a * b.sum := by
  induction b with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem product (x y : Paths) : (combine x y).sum = x.sum * y.sum := by
  unfold combine
  induction x with
  | nil => simp
  | cons a _ ih =>
    rw [List.flatMap_cons,List.sum_append,constant a y,ih,List.sum_cons,Nat.add_mul]

theorem split : Split := by
  intro x y u v
  refine ⟨product x y,?_⟩
  simp only [one,product,Nat.mul_assoc]

theorem noInteraction : NoInteraction := by
  intro a b c d
  simp only [product]
  ac_rfl

theorem marginals : Marginals := by
  intro x y u v
  rw [(split x y u v).2]
  constructor <;> intro h <;> rw [h] <;> grind

end Zodiac.Phrasing
