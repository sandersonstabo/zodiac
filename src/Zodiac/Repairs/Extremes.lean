import Zodiac.Repairs.Before
import Zodiac.Interior.Checks

namespace Zodiac.Repairs

open Rotation Clues Interior Partial Placement

def hardest := "AONDIVISIDNAS"
def phrase := "ONTHEDEFEATOF"

theorem canExtend {k : Key Char} (h : ok (base k)) : Extendable k := by
  obtain ⟨j,valid,same,_⟩ := realize h
  refine ⟨j,?_,valid⟩
  intro i hi
  exact same (i,k i) (List.mem_map.mpr ⟨i,by simpa [Rotation.old] using hi,rfl⟩)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem tight : ∀ m ∈ options, 8 ≤ estimate (decode hardest) m := by decide +kernel

theorem sharp : Sharp := by
  let k := decode hardest
  have hz : z13.map k = hardest.toList := by decide +kernel
  have data : ok (base k) ∧ ceiling k = 8 := by decide +kernel
  refine ⟨k,hz,?_,?_⟩
  · intro j hj m hm
    exact Nat.le_trans (tight m hm) (limit hj m (inside _ hm))
  rw [← data.2]
  exact upper (canExtend data.1)

theorem examplePhrase : Repairs.Example := by
  let k := decode phrase
  have data : ok (base k) ∧ (∀ i ∈ "ANM".toList, k i ∉ labels) ∧ floor k = 1 ∧ k '0' = 'E' := by
    decide +kernel
  refine ⟨k,by decide +kernel,?_,?_⟩
  · rw [← data.2.2.1]
    exact circle _ (canExtend data.1) data.2.1
  intro j hj s hs
  rw [← data.2.2.2]
  exact noCircle hj s hs

end Zodiac.Repairs
