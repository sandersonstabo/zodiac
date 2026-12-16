import Zodiac.Census.Pair

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def finalC (pad extend : Bool) : Sheet :=
  let fixed := restrict (stamped pad extend 'C') '0' 'E'
  ⟨demandBoth,forbid (restrict fixed 'K' 'S') 'A' 'S'⟩

def finalH (pad extend : Bool) : Sheet :=
  let fixed := restrict (stamped pad extend 'H') '0' 'E'
  ⟨demandBoth,forbid (setSix fixed extend 'S') 'A' 'S'⟩

theorem initial (h : core pad extend k) :
    k 'A' ≠ 'S' ↔ k 'A' = 'L' ∨ k 'A' = 'O' := by
  have := Form.front h.1
  grind

theorem countFinalC : Measured followC ⟨56,56,76,76⟩ := by
  apply measure finalC (by decide +kernel)
  intro p e k
  simp only [finalC,dualNeeded,followC,dual,finalFive,stamp,restricted (s := '0') (by decide +kernel),
    restricted (s := 'K') (by decide +kernel),
    forbidden (s := 'A') (by decide +kernel)]
  have good := @initial k p e
  grind

theorem countFinalH : Measured followH ⟨1260,56,2280,76⟩ := by
  apply measure finalH (by decide +kernel)
  intro p e k
  simp only [finalH,dualNeeded,followH,dual,finalFive,stamp,sixth,restricted (s := '0') (by decide +kernel),
    forbidden (s := 'A') (by decide +kernel)]
  have good := @initial k p e
  grind

end Zodiac.Census
