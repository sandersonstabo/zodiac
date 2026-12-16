import Zodiac.Marginal.Shifted

namespace Zodiac.Marginal.Tensor.Shifted

open Rotation

theorem move : Move := by
  intro c n o b
  rfl

theorem factorization : Factorization := by
  intro p k hk cue c n o b
  have four (a b c d e : Char) (xs : Word) :
      ((a::b::c::d::e::xs).take k) = [a,b,c,d].take k :=
    List.take_append_of_le_length (l₁ := [a,b,c,d]) (l₂ := e::xs) hk
  unfold mass prefixMass connection center ending term
  rw [show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by rfl,
      show List.range 5 = [0,1,2,3,4] by rfl]
  simp only [exchanged,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Nat.mul_one,factor,List.reverse_append,List.take_succ_cons,List.take_zero,
    List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,four]
  ac_rfl

theorem exactProduct : ExactProduct := by
  intro p k hk cue c w
  unfold product direct
  apply congruence
  intro o
  rw [distribute]
  apply congruence
  intro n
  rw [←Nat.mul_assoc,distribute]
  apply congruence
  intro b
  unfold matrix
  split
  · simp
  · rw [factorization p k hk]
    ac_rfl

theorem jointBound : JointBound := by
  intro p k hk cue c w scale hw
  rw [Nat.mul_add]
  refine Nat.add_le_add ?_ (bound p k hk cue c w scale hw)
  rw [exactProduct p k hk,exactProduct p k hk]
  unfold direct
  dsimp only
  rw [distribute]
  apply monotone
  intro o
  rw [distribute]
  apply monotone
  intro n
  rw [distribute]
  apply monotone
  intro b
  split
  · simp
  · rw [Nat.one_mul,show scale^3 = scale*scale*scale by simp [Nat.pow_succ]]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (hw n) (hw o)) (hw b))

end Zodiac.Marginal.Tensor.Shifted
