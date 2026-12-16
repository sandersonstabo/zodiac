import Zodiac.Attestation.Search

namespace Zodiac.Attestation

open Rotation Runs Window Inverse
open Conjunction (short matchesKey)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws : List Word}

structure Chart where
  tight : List (List Word)
  loose : List (List Word)

def readChart (r : Chart) (i : Nat) := if i = 0 then r.tight else r.loose

def pick (ts : List Chart) (j i : Nat) := readChart (ts.getD j ⟨[],[]⟩) i

def join (two : Bool) (p : Word) (tail : List Chart) (i : Nat) :=
  (words two p).flatMap fun w =>
    if quota w ≤ i then
      let suffix := pick tail (w.length-1) (i - quota w)
      ((suffix.map (w::·)).filter fun u => accepts two p u.flatten)
    else []

def chart (two : Bool) : Word → List Chart
  | [] => [⟨[[]],[[]]⟩]
  | c::p =>
    let tail := chart two p
    ⟨join two (c::p) tail 0,join two (c::p) tail 1⟩ :: tail

def parse (two : Bool) (p : Word) := pick (chart two p) 0 1

end Zodiac.Attestation
