import Zodiac.Linkage.Statements

namespace Zodiac.Linkage

variable {α β γ : Type}

theorem agree {xs : List α} {a b : α → Rat} (same : ∀ x ∈ xs, a x = b x) :
    total xs a = total xs b := by
  unfold total
  rw [List.map_congr_left same]

theorem weight_right (xs : List α) (w : α → Rat) (r : Rat) :
    total xs (fun x => w x * r) = total xs w * r := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Rat.add_mul] at ih ⊢
    rw [ih]

theorem weight_left (xs : List α) (w : α → Rat) (r : Rat) :
    total xs (fun x => r * w x) = r * total xs w := by
  rw [Rat.mul_comm r (total xs w), ← weight_right]
  exact agree fun x _ => Rat.mul_comm r (w x)

theorem divide (xs : List α) (w : α → Rat) (r : Rat) :
    total xs (fun x => w x / r) = total xs w / r := by
  simp only [Rat.div_def, weight_right]

theorem contract (xs : List α) (ys : List β) (f : α → Rat) (g : β → Rat) (p : Rat) :
    (total xs fun x => total ys fun y => f x * g y / p) = total xs f * total ys g / p := by
  simp only [divide,weight_left,weight_right]

theorem factorization : Factorization := by
  intro α β γ ss xs ys p l r
  simp only [score,mass,marginal]
  rw [← divide]
  apply agree
  intro s _
  rw [contract]
  grind

theorem baseline : Baseline := by
  intro α ss p f nonzero unit
  constructor
  · rw [← unit]
    apply agree
    intro s hs
    rw [Rat.mul_comm, Rat.mul_div_cancel (nonzero s hs)]
  · rw [← unit]
    exact agree fun s hs => Rat.mul_div_cancel (nonzero s hs)

theorem weightedProjection : WeightedProjection := by
  intro α ys proposed reference correction h hr hp
  apply agree
  intro y member
  have a := hp y member
  have b := hr y member
  grind

theorem rankCutoff : RankCutoff := by
  intro α examined rest beats threshold h
  rw [List.countP_append]
  omega

end Zodiac.Linkage
