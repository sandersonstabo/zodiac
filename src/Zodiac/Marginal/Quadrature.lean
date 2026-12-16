import Zodiac.Marginal.Average

namespace Zodiac.Marginal

theorem usageStep (xs as' : List Char) (a : Char) (nd : as'.Nodup) :
    countUse (a :: xs) as' = countUse xs as' + if a ∈ as' then 1 else 0 := by
  induction as' with
  | nil => simp [countUse]
  | cons b bs ih =>
    obtain ⟨hb,hn⟩ := List.nodup_cons.mp nd
    have h := ih hn
    simp only [countUse,List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq,List.mem_cons] at *
    by_cases ha : a = b
    · subst b
      simp [h,hb,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · simp [ha,h,Nat.add_assoc]

theorem usageBound (xs as' : List Char) (nd : as'.Nodup) :
    countUse xs as' ≤ xs.length := by
  induction xs with
  | nil =>
    simp [countUse,List.map_const']
  | cons x xs ih =>
    rw [usageStep xs as' x nd,List.length_cons]
    split <;> omega

theorem usageMinimum (xs as' : List Char) (lower : ∀ a ∈ as', 2 ≤ xs.count a) :
    2 * as'.length ≤ countUse xs as' := by
  induction as' with
  | nil => simp
  | cons b bs ih =>
    have h := ih (fun a ha => lower a (.tail _ ha))
    have b2 := lower b (.head _)
    simp only [countUse,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem degreeLimit : DegreeLimit := by
  intro xs as' len nd lower
  have h := Nat.le_trans (usageMinimum xs as' lower) (usageBound xs as' nd)
  omega

theorem coefficientRule : CoefficientRule := by
  unfold CoefficientRule
  decide +kernel

theorem linearSum (rows : List (Nat × Nat)) (p q : Nat → Nat) (a : Nat) :
    (rows.map fun u => u.2 * (a * p u.1 + q u.1)).sum =
    a * (rows.map fun u => u.2 * p u.1).sum + (rows.map fun u => u.2 * q u.1).sum := by
  induction rows with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [Nat.mul_add v.2,Nat.mul_add a,Nat.mul_left_comm v.2 a]
    ac_rfl

theorem uniformAverage : UniformAverage := by
  intro d bound terms valid
  induction terms with
  | nil => simp [weighted,mixture,flat,weights]
  | cons v vs ih =>
    have valid' := fun u (hu : u ∈ vs) => valid u (.tail _ hu)
    have coeff := coefficientRule d (List.mem_range.mpr (by omega)) v.1
      (List.mem_range.mpr (Nat.lt_succ_of_le (valid v (.head _))))
    have expand : weighted (mixture d (v :: vs)) =
        v.2 * weighted (powerMass d v.1) + weighted (mixture d vs) := by
      exact linearSum weights (powerMass d v.1) (mixture d vs) v.2
    have step : flat d (v :: vs) = v.2 * factorial v.1 * factorial (d-v.1) + flat d vs := rfl
    rw [expand,step,Nat.add_mul,Nat.mul_assoc v.2,coeff,ih valid',Nat.mul_add]
    ac_rfl

end Zodiac.Marginal
