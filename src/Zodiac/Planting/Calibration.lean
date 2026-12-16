import Zodiac.Planting.Images

namespace Zodiac.Planting

variable {α : Type} [DecidableEq α] {u m : List α} {draws : List (α → α)} {h : Nat}

theorem marginal (d : Design u m draws h) (w : α → Nat) :
    mass draws (planted u m w) = m.length*h*mass u w := by
  unfold planted
  rw [commute,← scale]
  apply same
  intro t ht
  rw [filtered]
  exact congrArg (· * w t) (frequency d t ht)

theorem unweighted (d : Design u m draws h) :
    draws.length * m.length = m.length*h*u.length := by
  let w := fun _ : α => 1
  have ones (xs : List α) : mass xs w = xs.length := by
    rw [constant (n:=1) (by intros; rfl),Nat.mul_one]
  have each (g) (hg : g ∈ draws) : planted u m w g = m.length := by
    rw [actual d hg,ones,List.length_map]
  have eq := marginal d w
  rwa [ones,constant each] at eq

theorem calibration : Calibration := by
  intro α inst u m draws h d w
  refine ⟨frequency d,fun _ mem => actual d mem w,marginal d w,?_⟩
  rw [marginal d,← Nat.mul_assoc draws.length,unweighted d]
  ac_rfl

theorem markov {β : Type} (xs : List β) (w : β → Nat) (k : Nat) :
    (xs.filter fun x => decide (k ≤ w x)).length*k ≤ mass xs w := by
  induction xs with
  | nil => simp [mass]
  | cons x t ih =>
    unfold mass at *
    by_cases good : k ≤ w x
    · simp [good,Nat.add_mul]
      omega
    simp [good]
    omega

theorem bound : Bound := by
  intro α inst u m draws h d w hm hw k
  have eq := (calibration u m draws h d w).2.2.2
  have actualSum : mass draws (fun g => u.length * mass (m.map g) w) =
      draws.length*(m.length * mass u w) := by
    rw [← eq,← scale]
    exact same fun g hg => congrArg (u.length * ·) (actual d hg w).symm
  have gt := Nat.mul_pos hm hw
  apply Nat.le_of_mul_le_mul_right _ gt
  rw [Nat.mul_assoc,← actualSum]
  exact markov draws (fun g => u.length*mass (m.map g) w) (k*(m.length*mass u w))

end Zodiac.Planting
