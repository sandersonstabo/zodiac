import Zodiac.Terms.Conflict

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {both : Bool} {b : Char}

def admits (pad extend both : Bool) (x : Word) :=
  ∃ y t, simultaneous pad extend x y ∧ position y distance t ∧
    (both = true → ∃ r, position y angle r ∧ apart angle distance r t)

def rule (pad extend both : Bool) (v : Word) :=
  basic pad extend v ∧ v.take 1 ⊆ long ∧ 'C' ∉ v ∧ 'H' ∉ v ∧
    (both = true → 'D' ∉ v.take (leadingCount extend))

def Criterion : Prop :=
  ∀ pad extend both x, admits pad extend both x ↔ accepts (rule pad extend both) x

def Cardinalities : Prop :=
  Size (admits false false false) 113218560 ∧ Size (admits false true false) 49533120 ∧
  Size (admits false false true) 88058880 ∧ Size (admits false true true) 33022080 ∧
  Size (admits true false false) 527446080 ∧ Size (admits true true false) 175815360 ∧
  Size (admits true false true) 410235840 ∧ Size (admits true true true) 117210240

end Zodiac.Projection
