import Zodiac.Clues.Masks

namespace Zodiac.Clues

open Rotation

def angle := "RADIANS".toList
def distance := "INCHES".toList

set_option maxRecDepth 10000
set_option maxHeartbeats 26000000

theorem hint_forward : screen angle distance forward ∧ (available angle distance).length = 49 := by
  decide +kernel

theorem hint_backward : screen distance angle backward ∧ (available distance angle).length = 70 := by
  decide +kernel

theorem unitExclusions : UnitExclusions := by
  intro k valid
  exact ⟨fun u => obey valid (by decide +kernel) u hint_forward.1,
         fun u => obey valid (by decide +kernel) u hint_backward.1⟩

end Zodiac.Clues
