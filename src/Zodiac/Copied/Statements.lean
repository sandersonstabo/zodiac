import Zodiac.Exempt.Statements
import Zodiac.Whole.Forced
import Zodiac.Overlap.Statements

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

def repaired := z32.eraseIdx 5
def sentence := "THIRTYTWORADIANSANDAQUARTERINCH".toList

def works (k : Key Char) (z : Word) :=
  Near z32 z ∧ phrase (z.map k) ∧ Overlap.joint z13 z k

def Necessary : Prop :=
  ∀ k z, works k z → z = repaired ∧ z.map k = sentence

def Attained : Prop :=
  ∃ k : Key Char, alphabetic k ∧ simple k ∧ works k repaired ∧ repaired.map k = sentence

def Location (v w m : Word) :=
  ' ' ∈ m →
  (m.length = w.length + 1 ∧ w = v.eraseIdx (m.idxOf ' ')) ∨
  (m.length = w.length ∧ ∃ b, w = v.set (m.idxOf ' ') b)

end Zodiac.Copied
