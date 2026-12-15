import Zodiac.Alignment.Blocks

namespace Zodiac.Alignment

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem perfect_count : (zero .perfect).length = 128 := by decide +kernel
theorem near_count : (zero .close).length = 1232 := by decide +kernel
theorem partial_count : (zero .four).length = 5120 := by decide +kernel

end Zodiac.Alignment
