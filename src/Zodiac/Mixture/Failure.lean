import Zodiac.Mixture.Retention

namespace Zodiac.Mixture

theorem failure : Failure := by
  intro ε pos small
  have sq := Rat.mul_pos pos pos
  have cube := Rat.mul_pos sq pos
  have sqLow : ε*ε < ε := by simpa using Rat.mul_lt_mul_of_pos_left small pos
  have cubeLow : ε*ε*ε < ε*ε := by simpa using Rat.mul_lt_mul_of_pos_left small sq
  have complement : 0 < 1-ε := by grind
  have smaller : (1-ε)*(1-ε) < 1-ε := by
    simpa using Rat.mul_lt_mul_of_pos_left (show 1-ε < 1 by grind) complement
  have bottom : 0 < 1-ε*ε*ε := by grind
  let yes := (1-ε)*(1-ε)/(1-ε*ε*ε)
  let no := ε*ε/(ε*ε*ε)
  have h : yes * (1-ε*ε*ε) = (1-ε)*(1-ε) := Rat.div_mul_cancel (Rat.ne_of_gt bottom)
  have yesLow : 0 ≤ yes := (scale bottom (Rat.mul_nonneg (by grind) (by grind)) (by grind)).1
  have yesHigh : yes < 1 := by
    apply Rat.lt_of_mul_lt_mul_right _ (show 0 ≤ 1-ε*ε*ε by grind)
    rw [h,Rat.one_mul]
    grind
  have eq : ε * no = 1 := by
    have v : no * (ε*ε*ε) = ε*ε := Rat.div_mul_cancel (Rat.ne_of_gt cube)
    grind
  have noPos : 0 < no := by
    apply Rat.lt_of_mul_lt_mul_left _ (show 0 ≤ ε by grind)
    rw [eq,Rat.mul_zero]
    decide
  have good : 0 < yes + no := by grind
  have term := Rat.mul_nonneg (show 0 ≤ ε by grind) yesLow
  unfold adjusted
  simp only [show 1-(1-ε) = ε by grind,show 1-(1-ε*ε*ε) = ε*ε*ε by grind]
  change yes/(yes+no) < ε
  apply Rat.lt_of_mul_lt_mul_right _ (show 0 ≤ yes+no by grind)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt good),Rat.mul_add,eq]
  grind

end Zodiac.Mixture
