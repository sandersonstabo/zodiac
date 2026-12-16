import Zodiac.Correction.Sufficient
import Zodiac.Correction.Angles
import Zodiac.Correction.Distances

namespace Zodiac.Correction

theorem checked : Audited := by
  intro d
  cases d
  · exact angles
  exact distances

theorem necessary : Necessary := necessaryWhen checked

theorem exclusive : Exclusive := exclusiveWhen necessary

end Zodiac.Correction
