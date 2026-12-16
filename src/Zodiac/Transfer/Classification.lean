import Zodiac.Transfer.Angles
import Zodiac.Transfer.Distances
import Zodiac.Transfer.Conclusion

namespace Zodiac.Transfer

theorem checkedWords : AllTested := by
  intro d
  cases d
  · exact angles
  exact distances

theorem exactResult : Exact := exactWhen checkedWords

theorem classification : Classification := onlyWhen checkedWords

theorem completeResult : Complete := allWhen checkedWords

end Zodiac.Transfer
