import Zodiac.Boxes.Emission

namespace Zodiac.Boxes

variable {α β : Type}

theorem splitMass (space : List α) (w : α → Nat) (p q : α → Bool)
    (disjoint : ∀ x ∈ space, p x = true → q x = false) :
    mass space w (fun x => p x || q x) = mass space w p + mass space w q := by
  induction space with
  | nil => rfl
  | cons x xs ih =>
    have e := ih (by intro y hy; exact disjoint y (by simp [hy]))
    have d := disjoint x (by simp)
    unfold mass at *
    cases h : p x
    · cases h2 : q x <;> simp [h,h2,e] <;> omega
    simp [h,d h,e,Nat.add_assoc]

theorem disjoint : Disjoint := by
  intro α β space w boxes allows unique
  induction boxes with
  | nil => have z : space.filter (fun _ => false) = [] := by induction space <;> simp_all
           simp [mass,z]
  | cons a rest ih =>
    have tail : ∀ x ∈ space, (rest.filter fun b => allows b x).length ≤ 1 := by
      intro x hx
      have n := unique x hx
      cases h : allows a x
      · simpa [h] using n
      simp only [List.filter_cons,h,ite_true,List.length_cons] at n
      exact Nat.le_trans (Nat.le_succ _) n
    have separate : ∀ x ∈ space, allows a x = true → (rest.any fun b => allows b x) = false := by
      intro x hx yes
      have k := unique x hx
      simp [yes] at k
      simp_all
    simp only [List.any_cons,List.map_cons,List.sum_cons]
    rw [splitMass _ _ _ _ separate,ih tail]

theorem gain : Gain := by
  intro a b c d hb hd
  have pos := Rat.mul_pos hb hd
  have e : c/d * (b*d) = c*b := by
    have h := Rat.div_mul_cancel (a := c) (Rat.ne_of_gt hd)
    grind
  have f : a/b * (b*d) = a*d := by
    rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  constructor
  · intro h
    simpa only [e,f] using Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ b*d by grind)
  intro h
  apply Rat.le_of_mul_le_mul_right _ pos
  rwa [e,f]

end Zodiac.Boxes
