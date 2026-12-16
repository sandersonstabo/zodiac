import Zodiac.Orders.Statements
import Zodiac.Orders.Population
import Zodiac.Reversal.Route

namespace Zodiac.Orders

set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

theorem routes : Routes := by
  unfold Routes
  decide +kernel

end Zodiac.Orders
