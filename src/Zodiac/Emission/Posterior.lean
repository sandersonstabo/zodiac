import Zodiac.Emission.Restriction

namespace Zodiac.Emission

theorem singleLikelihood : SingleLikelihood := by
  intro m q e f a xs diff same
  induction xs with
  | nil => simp [chain]
  | cons b xs ih =>
    have h := same b (.head _)
    subst b
    have rest := ih (fun c hc => same c (.tail _ hc))
    rw [chain,rest,List.length_cons,Nat.pow_succ]
    simp [cost,weight,Ne.symm diff,Nat.mul_comm]

theorem reweighting : Reweighting := by
  intro m q e u v f g a xs ys hf hg
  simp only [restricted,joint,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]
  by_cases same : ∀ b ∈ xs, b = a
  · rw [singleLikelihood m q e f a xs hf same,singleLikelihood m q e g a xs hg same]
    ac_rfl
  · simp only [tied,ite_eq_right same,Nat.mul_zero,Nat.add_zero]
    ac_rfl

theorem switch : Switch := by
  intro m q e u v f a b xs diff
  have h : ¬ ∀ c ∈ xs ++ [b], c = a := fun eq => diff (eq b (by simp))
  simp only [restricted,tied,ite_eq_right h,Nat.mul_zero,Nat.add_zero]

theorem scaling : Scaling := by
  intro m q e u v f a xs diff same
  have all : ∀ b ∈ a::xs, b = a := by simpa only [List.forall_mem_cons] using And.intro (rfl : a = a) same
  rw [restricted,singleLikelihood m q e f a _ diff all,tied,ite_eq_left all,List.length_cons,
    Nat.pow_succ,Nat.pow_succ]
  ac_rfl

end Zodiac.Emission
