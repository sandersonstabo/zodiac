import Zodiac.Interior.Scope
import Zodiac.Capacities.Numbers

namespace Zodiac.Interior

open Capacities Counting

set_option maxRecDepth 20480
set_option maxHeartbeats 50000000

theorem number : Size (Admits true (.excluding labels)) 21589303680 := by
  have n : Capacities.number true (.excluding labels) = 21589303680 := by
    decide +kernel
  rw [← n]
  exact computed _ _

end Zodiac.Interior
