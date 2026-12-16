import Zodiac.Omission.Reduction

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def additional (pad extend : Bool) (x : Word) :=
  edited pad extend x ∧ ¬ nearby pad extend x

def SubstitutionTotals : Prop :=
  Size (nearby false false) 186563474 ∧
  Size (nearby false true) 71553412 ∧
  Size (nearby true false) 768936460 ∧
  Size (nearby true true) 230999834

def AdditionalTotals : Prop :=
  Size (additional false false) 20510 ∧
  Size (additional false true) 2272 ∧
  Size (additional true false) 2356 ∧
  Size (additional true true) 152

def EditTotals : Prop :=
  Size (edited false false) 186583984 ∧
  Size (edited false true) 71555684 ∧
  Size (edited true false) 768938816 ∧
  Size (edited true true) 230999986

def Counts (P : Key Char → Prop) (n : Nat) :=
  ∃ R : Word → Prop, Size R n ∧ (∀ v, R v → v.length = 8) ∧
    ∀ k, R (signs.map k) ↔ P k

end Zodiac.Census
