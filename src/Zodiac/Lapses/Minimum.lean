import Zodiac.Lapses.Bound

namespace Zodiac.Lapses

def certified (m : Mask) : Bool :=
  if eligible m then bound m == 4 && cost m standard == 4
  else bound m > 4

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem maskCheck : ∀ m : Mask, certified m = true := by decide +kernel

theorem recognition : Recognition := by
  have lower (m : Mask) (c : Schedule) := bound_valid m c
  refine ⟨?_,?_,?_⟩
  · intro m c
    have h := maskCheck m
    cases e : eligible m <;> simp [certified,e] at h <;> specialize lower m c <;> omega
  · intro m
    have h := maskCheck m
    constructor
    · rintro ⟨c,_,cost4⟩
      cases e : eligible m
      · simp [certified,e] at h
        specialize lower m c
        omega
      · rfl
    · intro e
      simp [certified,e] at h
      exact ⟨standard,order_valid,h.2⟩
  · decide +kernel

end Zodiac.Lapses
