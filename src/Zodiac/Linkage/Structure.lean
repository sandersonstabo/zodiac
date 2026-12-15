import Zodiac.Linkage.Projection

namespace Zodiac.Linkage

def SharedBias : Prop :=
  ∀ {α : Type} (ss : List α) (p f g : α → Rat), (∀ i ∈ ss, 0 < p i) →
    total ss p = 1 → total ss f = 1 → total ss g = 1 →
    score ss p f g = 1 + total ss (fun i => (f i - p i) * (g i - p i) / p i)

def RepeatedContext : Prop :=
  ∀ {α : Type} (ss : List α) (p f : α → Rat), (∀ i ∈ ss, 0 < p i) →
    total ss p = 1 → total ss f = 1 →
    1 ≤ score ss p f f ∧ (score ss p f f = 1 ↔ ∀ i ∈ ss, f i = p i)

variable {α : Type}

theorem difference (ss : List α) (a b : α → Rat) :
    total ss (fun i => a i - b i) = total ss a - total ss b := by
  induction ss with
  | nil => simp [total,Rat.sub_self]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem sharedBias : SharedBias := by
  intro α ss p f g pos pi fi gi
  have id : (total ss fun i => (f i - p i) * (g i - p i) / p i) =
      total ss (fun i => (f i * g i / p i - f i) - (g i - p i)) := by
    apply agree
    intro s h
    have a := pos s h
    have b : p s ≠ 0 := by grind
    grind
  rw [id,difference,difference,difference,pi,fi,gi]
  unfold score
  grind

theorem distance (ss : List α) (p f : α → Rat) (pos : ∀ i ∈ ss, 0 < p i) :
    let d := total ss fun i => (f i - p i) * (f i - p i) / p i
    0 ≤ d ∧ (d = 0 ↔ ∀ i ∈ ss, f i = p i) := by
  induction ss with
  | nil => simp [total]
  | cons x xs ih =>
    have h := ih (fun s hs => pos s (List.mem_cons_of_mem _ hs))
    have px := pos x (List.mem_cons_self)
    have zero : 0 ≤ (f x - p x) * (f x - p x) / p x := by
      rw [Rat.div_def]
      apply Rat.mul_nonneg _ (Rat.le_of_lt (Rat.inv_pos.mpr px))
      by_cases g : f x - p x < 0
      · have v : 0 ≤ -(f x - p x) := by grind
        have z := Rat.mul_nonneg v v
        grind
      · exact Rat.mul_nonneg (by grind) (by grind)
    have eq : (f x - p x) * (f x - p x) / p x = 0 ↔ f x = p x := by grind
    simp only [total, List.map_cons, List.sum_cons, List.mem_cons] at h ⊢
    grind

theorem repeatedContext : RepeatedContext := by
  intro α ss p f pos pi fi
  have h := distance ss p f pos
  rw [sharedBias ss p f f pos pi fi fi]
  grind

end Zodiac.Linkage
