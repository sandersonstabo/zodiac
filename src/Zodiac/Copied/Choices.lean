import Zodiac.Copied.Statements

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

abbrev Choice := Char × Char × Char

def spare := "BFGJKLMPVXZ".toList
def alternatives := "ABCDEFGIJKLMNPQRSUVWXYZ".toList

def assignment (q : Choice) : Key Char
  | 'N' => q.1
  | '0' => q.2.1
  | 'K' => q.2.2
  | s => atPos sentence (repaired.idxOf s)

def selected (k : Key Char) : Choice := (k 'N',k '0',k 'K')

def allowed (q : Choice) :=
  q.1 ∈ 'O'::spare ∧ q.2.1 ∈ spare ∧ q.2.2 ∈ alternatives ∧
  q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2

def separate (q : Choice) :=
  q.1 ≠ 'O' ∧ q.2.2 ∉ "EIW".toList ∧ q.1 ≠ q.2.2

def Classification : Prop :=
  ∀ (k : Key Char) z, (alphabetic k ∧ works k z) ↔
    z = repaired ∧ allowed (selected k) ∧
    ∀ c ∈ z13 ++ z32, k c = assignment (selected k) c

def reads (x : Word) (d : Bool) :=
  ∃ k z, alphabetic k ∧ works k z ∧ (d → simple k) ∧ z13.map k = x

def Counts : Prop :=
  ∀ d : Bool, ∃ xs : List Word, xs.Nodup ∧ xs.length = (if d then 1980 else 2662) ∧
    ∀ x, x ∈ xs ↔ reads x d

end Zodiac.Copied
