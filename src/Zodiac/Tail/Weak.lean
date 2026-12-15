import Zodiac.Agreement.Minimum
import Zodiac.Tail.Statements

namespace Zodiac.Tail

open Agreement

theorem weak : Weak := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have scores : ∀ n ∈ List.range 6, distance (z13.zip ((decoded.drop n).take 13)) =
      [3,5,3,4,3,5].getD n 0 := by decide +kernel
  intro n hn
  rw [← scores _ hn]
  exact optimal _

end Zodiac.Tail
