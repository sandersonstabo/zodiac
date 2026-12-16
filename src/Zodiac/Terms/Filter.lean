import Zodiac.Terms.Neighbors

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

open Numbers (names)
open Clues (Mark Mask Matches)

set_option maxHeartbeats 120000000 in
theorem survivingTable :
    (∀ v ∈ swaps distance, testedNames angle v) ∧ (∀ u ∈ swaps angle, testedNames u distance) :=
  by decide +kernel

end Zodiac.Terms
