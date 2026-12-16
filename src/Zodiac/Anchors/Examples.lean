import Zodiac.Anchors.Later

namespace Zodiac.Anchors

open Rotation Clues Interior Partial

def pairKey (x z : Char) : Mask :=
  [('E',x),('z',z),('0','O'),('N','M'),('K','T')] ++ inner (later 13)

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

theorem pairs : ∀ x ∈ second, ∀ z ∈ crosses,
    ok (pairKey x z) ∧ under (pairKey x z) (later 13) ≤ 2 := by
  decide +kernel

end Zodiac.Anchors
