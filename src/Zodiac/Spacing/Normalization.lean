import Zodiac.Spacing.Renewal

namespace Zodiac.Spacing

theorem loses (H : Histogram) (n : Nat) :
    survive H n = survive H (n+1) + endings H n := by
  induction H with
  | nil => rfl
  | cons v vs ih =>
    simp only [survive,endings,List.map_cons,List.sum_cons] at *
    grind

theorem slides (H : Histogram) (n : Nat) :
    internal H n = internal H (n+1) + survive H n := by
  induction H with
  | nil => rfl
  | cons v vs ih =>
    simp only [internal,survive,List.map_cons,List.sum_cons] at *
    by_cases h : n ≤ v.1
    · rw [ite_eq_left h, show v.1+1-n = v.1+1-(n+1)+1 by omega,Nat.succ_mul]
      omega
    rw [ite_eq_right h,show v.1+1-n = 0 by omega,show v.1+1-(n+1) = 0 by omega]
    omega

theorem telescope (last first : Nat → Nat) (step : ∀ i, last i = last (i+1) + first i)
    (v n : Nat) :
    last n * v + ((List.range n).map fun i => first i * v).sum = last 0 * v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    rw [step n,Nat.add_mul] at ih
    omega

theorem close (tokens : Nat) (last first next : Nat → Nat) (n : Nat)
    (step : ∀ i, last i = last (i+1) + first i)
    (known : ∀ m, m < n → next m = tokens^(m+1)) :
    renewal tokens last first next n = last 0 * tokens^n := by
  have same : ((List.range n).map fun i => first i * tokens^i * next (n-1-i)) =
      ((List.range n).map fun i => first i * tokens^n) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [known _ (by omega),Nat.mul_assoc,← Nat.pow_add,show i+(n-1-i+1) = n by omega]
  rw [renewal,same]
  exact telescope last first step _ _

theorem normalization : Normalization := by
  intro H B W tokens chars hb hw n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have prev : ∀ m, m < n → B m = tokens^(m+1) := fun m h => (ih m h).1
    constructor
    · rw [hb,close _ _ _ _ _ (loses H) prev,Nat.pow_succ,Nat.mul_comm]
    rw [hw,close _ _ _ _ _ (slides H) prev]

end Zodiac.Spacing
