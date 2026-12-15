import Zodiac.Reversal.Route
import Zodiac.Agreement.Minimum

namespace Zodiac.Reversal

open Agreement

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem publicCosts : PublicCosts := by
  have table : ∀ b : Fin 3, ∀ j : Fin 4,
      distance (observed b.val (proposals.getD j.val "")) =
      ([[2,2,2,2],[1,1,0,0],[2,2,2,2]].getD b.val [] |>.getD j.val 99) := by
    decide +kernel
  intro b j
  rw [← table b j]
  exact optimal _

theorem shortCosts : ShortCosts := by
  have table : ∀ a : Fin 22, distance (shortObserved a.val) =
      ([3,4,5,4,4,5,3,3,4,3,3,3,4,3,4,5,5,5,4,5,4,5].getD a.val 99) := by
    decide +kernel
  intro a
  rw [← table a]
  exact optimal _

end Zodiac.Reversal
