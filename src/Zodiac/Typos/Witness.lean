import Zodiac.Typos.Readings

namespace Zodiac.Typos

open Turns Precedence

def sample : Schedule :=
  let mapping := z13.zip "AIMNOTONOYMAN".toList ++ z32.zip "DBGJKELYANFIVEINCHESSIXRADIANSPB".toList
  ⟨fun c => (mapping.lookup c).getD 'B',"AHL9GC6OfJX8RVE|#kNMTz0W%DPFK?j[".toList⟩

theorem shortSample : near sample.key := by
  apply (readings _).mpr
  exact Or.inr (Or.inr (by unfold flipped Clues.Matches; decide +kernel))

theorem longSample : complete sample.key ["SIX"] ["FIVE"] 20 10 :=
  ⟨by unfold valid; decide +kernel,by unfold valid; decide +kernel,
   confirm (by decide +kernel) (by decide +kernel),confirm (by decide +kernel) (by decide +kernel),
   by unfold apart; decide +kernel⟩

theorem escape : Escape := ⟨fun _ _ _ _ _ => must,_,_,_,_,_,shortSample,longSample⟩

set_option maxHeartbeats 3000000 in
theorem costs : CoversAll sample ∧ both skips sample = 5 := by
  unfold CoversAll Multiplicity.Upper
  decide +kernel

end Zodiac.Typos
