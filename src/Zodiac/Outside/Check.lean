import Zodiac.Outside.Chart

namespace Zodiac.Outside

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (present lexicon first second)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

def start (d f : Char) := ['O',d,' ',' ',' ','C',' ',f]
def finish := "OUTWE  ".toList

def endings := ["OUTWEAR","OUTWEEK","OUTWELL","OUTWENT","OUTWERE","OUTWEST"].map String.toList

theorem possibilities : parse finish = endings := by decide +kernel

theorem empty : ∀ f ∈ "FS".toList, ∀ x ∈ parse (start ' ' f), x.count 'O' ≠ 3 := by
  decide +kernel

def tests (f : Char) (i : Nat) := ((edits (start 'L' f)).drop (4*i)).take 4

def freeOf (f : Char) (i : Nat) := (tests f i).any (nearO (start 'L' f)) == false

theorem checkF0 : freeOf 'F' 0 = true := by decide +kernel
theorem checkF1 : freeOf 'F' 1 = true := by decide +kernel
theorem checkF2 : freeOf 'F' 2 = true := by decide +kernel
theorem checkF3 : freeOf 'F' 3 = true := by decide +kernel
theorem checkF4 : freeOf 'F' 4 = true := by decide +kernel
theorem checkF5 : freeOf 'F' 5 = true := by decide +kernel
theorem checkF6 : freeOf 'F' 6 = true := by decide +kernel
theorem checkF7 : freeOf 'F' 7 = true := by decide +kernel
theorem checkF8 : freeOf 'F' 8 = true := by decide +kernel

theorem checkS0 : freeOf 'S' 0 = true := by decide +kernel
theorem checkS1 : freeOf 'S' 1 = true := by decide +kernel
theorem checkS2 : freeOf 'S' 2 = true := by decide +kernel
theorem checkS3 : freeOf 'S' 3 = true := by decide +kernel
theorem checkS4 : freeOf 'S' 4 = true := by decide +kernel
theorem checkS5 : freeOf 'S' 5 = true := by decide +kernel
theorem checkS6 : freeOf 'S' 6 = true := by decide +kernel
theorem checkS7 : freeOf 'S' 7 = true := by decide +kernel
theorem checkS8 : freeOf 'S' 8 = true := by decide +kernel

end Zodiac.Outside
