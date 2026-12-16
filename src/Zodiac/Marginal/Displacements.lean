import Zodiac.Marginal.Labels

namespace Zodiac.Marginal.Ordering

theorem knownOrders : KnownOrders := by
  unfold KnownOrders
  decide +kernel

theorem partition : Partition := by
  unfold Partition
  decide +kernel

theorem original : Original := by
  unfold Original
  decide +kernel

end Zodiac.Marginal.Ordering
