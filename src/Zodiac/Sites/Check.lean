import Zodiac.Sites.Route

namespace Zodiac.Sites

set_option maxRecDepth 12000
set_option maxHeartbeats 60000000

theorem replaced : Tested .replace 11 'E' (recover .replace) := by
  unfold Tested
  decide +kernel

theorem dropped : Tested .omit 11 'E' (recover .omit) := by
  unfold Tested
  decide +kernel

theorem necessary : Necessary := by
  intro k op h
  cases op
  · exact needed replaced k h
  exact needed dropped k h

end Zodiac.Sites
