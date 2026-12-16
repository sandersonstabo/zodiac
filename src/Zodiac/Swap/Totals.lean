import Zodiac.Swap.Sections

namespace Zodiac.Swap

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

theorem lostCount : net .lost = 34604384 := by decide +kernel
theorem keptCount : net .held = 22968350650 := by decide +kernel

end Zodiac.Swap
