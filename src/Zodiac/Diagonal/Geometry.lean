import Zodiac.Diagonal.Statements

namespace Zodiac.Diagonal

open Profiles Intervals

theorem returnColumn (j : Nat) : (9*j*2)%17 = j%17 ∧ ((9*j+1)*2)%17 = (j+2)%17 := by
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem route : Route := by
  unfold Route
  decide +kernel

theorem native : Native := by
  refine ⟨by decide +kernel,?_⟩
  intro k
  refine ⟨⟨rfl,rfl⟩,?_⟩
  change [k '0',k '0',k 'N'] ≠ ['N','O','T']
  simp
  grind

end Zodiac.Diagonal
