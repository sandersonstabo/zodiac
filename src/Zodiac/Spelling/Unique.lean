import Zodiac.Spelling.Position
import Zodiac.Interior.Checks
import Zodiac.Agreement.Minimum

namespace Zodiac.Spelling.Example

open Rotation Clues

def observations := (z13.zip printed ++ target.mask).eraseDups

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem attainable : Fits source target printed := by
  have good : Interior.ok observations := by decide +kernel
  obtain ⟨k,valid,agree,_⟩ := Interior.realize good
  have output : z13.map k = printed := by
    apply (matched _ _ _ (by decide +kernel)).mpr
    exact fun q hq => agree q (by simp [observations,hq])
  refine ⟨k,valid,output,?_,fun q hq => agree q (by simp [observations,hq])⟩
  let preset := Placement.decode "EEFFOCOROTFER"
  have eq : ∀ q ∈ z13.zip source, k q.1 = preset q.1 := by
    rintro ⟨i,a⟩ hi
    exact (Placement.decoded (w := "EEFFOCOROTFER") output (List.of_mem_zip hi).1).symm
  rw [Agreement.unchanged k preset eq]
  decide +kernel

theorem unique : Unique := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro w hw p hp r
  constructor
  · exact required hw hp
  rintro ⟨rfl,rfl,rfl⟩
  exact attainable

end Zodiac.Spelling.Example
