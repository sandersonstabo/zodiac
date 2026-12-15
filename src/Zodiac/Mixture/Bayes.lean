import Zodiac.Mixture.Statements
import Zodiac.Search.Bounds

namespace Zodiac.Mixture

open Search

variable {α : Type} {a b : Model α}

theorem twice (x : Rat) : 2 * (x/2) = x := by
  rw [Rat.mul_comm,Rat.div_mul_cancel (by decide)]

theorem scale {x y : Rat} (pos : 0 < y) (lo : 0 ≤ x) (hi : x ≤ y) :
    0 ≤ x / y ∧ x / y ≤ 1 := by
  have h : y ≠ 0 := by grind
  have z := Rat.div_mul_cancel (a := x) h
  constructor
  · apply Rat.le_of_mul_le_mul_left _ pos
    rw [Rat.mul_zero,Rat.mul_comm,z]
    exact lo
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [Rat.mul_one,Rat.mul_comm,z]
  exact hi

theorem valid (ha : Admissible a) (hb : Admissible b) : Admissible (update a b) := by
  intro w n
  have x := nonnegative ha w n
  have y := nonnegative hb w n
  have lowA := nonnegative ha w (n+1)
  have lowB := nonnegative hb w (n+1)
  have highA := decreasing ha w n
  have highB := decreasing hb w n
  rw [product] at lowA lowB highA highB
  simp only [update]
  split
  · decide
  exact scale (by grind) (by grind) (by grind)

theorem bayes : Bayes := by
  intro α a b ha hb
  refine ⟨valid ha hb,?_⟩
  intro w n
  induction n with
  | zero => simp only [product,path]; have := twice (1+1); grind
  | succ n ih =>
    rw [product,ih]
    unfold path
    rw [product,product]
    simp only [update]
    have x := nonnegative ha w n
    have y := nonnegative hb w n
    split
    · have u : product a w n = 0 := by grind
      have v : product b w n = 0 := by grind
      rw [u,v]
      simp
      have := twice (0+0)
      grind
    rename_i h
    have z := Rat.div_mul_cancel (a := product a w n * a w n + product b w n * b w n) h
    have e : (2 : Rat) ≠ 0 := by decide
    have p := Rat.div_mul_cancel (a := product a w n + product b w n) e
    have q := Rat.div_mul_cancel (a := product a w n * a w n + product b w n * b w n) e
    grind

end Zodiac.Mixture
