import Zodiac.Turns.Statements

namespace Zodiac.Turns

open Rotation Clues Partial

def stock := "AENz0KM[C9J|#Okf8?RTGX6FDVj%HLPW".toList

def assign (s : String) : Schedule :=
  ⟨fun c => s.toList.getD (stock.idxOf c) ' ',stock⟩

def proposed := assign "AIMNOTNRDBZZZHZINCESZZZZZZZRAASZ"
def adjusted := assign "ABMNOTNIFGZZRADSZZINCHESZZZZZZZZ"

instance (w : Schedule) (x y : Char) (p : Covering.Spot) : Decidable (Exact w x y p) := by
  unfold Exact CoversAll Matches Multiplicity.Upper
  infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem minima : Minima := by
  refine ⟨⟨adjusted,?_⟩,⟨proposed,?_⟩⟩ <;> decide +kernel

end Zodiac.Turns
