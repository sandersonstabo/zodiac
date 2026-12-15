import Zodiac.Lapses.Majority
import Zodiac.Lapses.Prediction

namespace Zodiac.Lapses

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem rules : ∀ m : Mask, (!eligible m ||
    ([0,1,3,5].all (chosen m) &&
      (changes m standard == [(98,'8','7'),(108,'E','F'),(147,'8','7'),(233,'N','H')]))) = true :=
  by decide +kernel

theorem prediction : Prediction := by
  intro m c h z
  have he := (fullMinimum.2.2.2.2.2 m).mp ⟨c,h,z⟩
  have r := rules m
  simp only [he,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at r
  refine ⟨r.1,Eq.trans ?_ r.2⟩
  apply List.map_congr_left
  intro i hi
  have p : ∀ b ∈ [0,1,3,5], target b ∈ letters := by decide +kernel
  simp only [predicted,atSlot,fixed m c h z _ (p i hi)]

end Zodiac.Lapses
