import Zodiac.Spacing.Bounds

namespace Zodiac.Spacing

variable {k : Nat} {x y : Bound} {a b : Counts}

theorem fixed (k : Nat) (a : Counts) : covers k (tight k a) a := by
  simp [covers,tight]

theorem chooseLeft (y : Bound) (h : covers k x a) : covers k (best x y) a := by
  simp only [covers,best] at *
  omega

theorem chooseRight (x : Bound) (h : covers k y a) : covers k (best x y) a := by
  simp only [covers,best] at *
  omega

theorem plus (u : covers k x a) (v : covers k y b) : covers k (unite x y) (add a b) := by
  exact ⟨Nat.add_le_add u.1 v.1, Nat.add_le_add u.2.1 v.2.1,
    by simpa [score,add,unite,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using Nat.add_le_add u.2.2 v.2.2⟩

theorem times (u : covers k x a) (v : covers k y b) : covers k (chain x y) (append a b) := by
  have c := Nat.mul_le_mul u.1 v.2.1
  have d := Nat.mul_le_mul u.2.1 v.1
  refine ⟨Nat.mul_le_mul u.1 v.1,?_,?_⟩
  · simpa [append, chain, Nat.add_comm] using Nat.add_le_add d c
  apply Nat.le_min.mpr
  constructor
  · have e : score k (append a b) = score k a * b.exactWays + a.exactWays * b.oneWay := by
      simp only [score,append]
      grind
    rw [e]
    exact Nat.add_le_add (Nat.mul_le_mul u.2.2 v.1) c
  have e : score k (append a b) = a.oneWay * b.exactWays + a.exactWays * score k b := by
    simp only [score,append]
    grind
  rw [e]
  exact Nat.add_le_add d (Nat.mul_le_mul u.1 v.2.2)

theorem suffix : Suffix := by
  intro α β γ k f g left right x s t injective h1 h2
  constructor
  · simp [rightOf,h1.1,h2.1]
  intro y ne
  change covers k (rightOf k s t).other (append (f (left y)) (g (right y)))
  by_cases first : left y = left x
  · have rest : right y ≠ right x := fun eq => ne (injective y first eq)
    rw [first,h1.1]
    exact chooseLeft _ (times (fixed _ _) (h2.2 (right y) rest))
  apply chooseRight
  apply times (h1.2 _ first)
  by_cases last : right y = right x
  · rw [last,h2.1]
    exact chooseLeft _ (fixed _ _)
  exact chooseRight _ (h2.2 _ last)

theorem sumBound : SumBound := by
  intro α k x segments h
  induction segments with
  | nil => simp [accounts,covers,score]
  | cons t ts ih =>
    have u := h t (by simp)
    have v := ih (by intro e he; exact h e (by simp [he]))
    simp only [List.map_cons,List.foldr_cons]
    constructor
    · simp only [combine,u.1,v.1]
    exact fun y ne => plus (u.2 y ne) (v.2 y ne)

theorem certified : Certified := by
  intro α k f x s h
  rw [h.1]
  exact ⟨fun hi y ne => Nat.lt_of_le_of_lt (h.2 y ne).2.2 hi,
    fun hi y ne => Nat.lt_of_le_of_lt (h.2 y ne).1 hi⟩

end Zodiac.Spacing
