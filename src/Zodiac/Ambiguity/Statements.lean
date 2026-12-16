import Zodiac.Conjunction.Totals

namespace Zodiac.Ambiguity

open Rotation Runs Counting Window Inverse Terms
open Projection (grows respects selections selectedLength)
open Conjunction (short readOff sequence big)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {ps : List Word} {p : Word} {event : Nat → Bool}

def possible (pad extend : Bool) (x : Word) (a : Char) :=
  a ∈ Forward.options pad ∧ short pad extend (some a) x

def compatible (pad extend : Bool) (x : Word) := ∃ a, possible pad extend x a

def classOf (pad extend : Bool) (n : Nat) (x : Word) := Size (possible pad extend x) n

def total (pad extend : Bool) :=
  if pad then (if extend then 14400 else 81600) else (if extend then 6600 else 26280)

def spectrum (pad extend : Bool) :=
  if pad then
    if extend then [0,0,0,0,0,3360,7680,3360] else [0,0,0,0,6720,30240,34560,10080]
  else
    if extend then [360,2880,3360] else [3240,12960,10080]

def All : Prop := ∀ pad extend, Size (compatible pad extend) (total pad extend)

def Distribution : Prop :=
  ∀ pad extend n, 1 ≤ n → Size (classOf pad extend n) ((spectrum pad extend).getD (n-1) 0)

def Exhaustion : Prop :=
  ∀ pad extend x a, possible pad extend x a → ∀ b ∈ Forward.options pad,
    possible pad extend x b ↔ b ∉ x

end Zodiac.Ambiguity
