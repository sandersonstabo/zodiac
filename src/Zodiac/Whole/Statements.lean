import Zodiac.Local.Statements
import Zodiac.Forward.Statements

namespace Zodiac.Whole

open Rotation Window Inverse
open Forward (Near)
open Grammar (Expr)
open Local (menu joins text headText)

set_option maxRecDepth 32768
set_option maxHeartbeats 98000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {d link : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {q p : Expr} {s : String}

def phrase (w : Word) :=
  ∃ d, ∃ q ∈ menu d, ∃ s ∈ joins, ∃ p ∈ menu (!d), w = text d q s p

def Exact : Prop :=
  ∀ w, phrase w → ¬ copiesAgree w

def Restriction : Prop :=
  ∀ w y, phrase w → Near w y → copiesAgree y →
    (w.length = 31 ∨ w.length = 32) ∧ atPos y 8 ≠ atPos y 25

def NoFirst : Prop :=
  ∀ (k : Key Char) w, phrase w → Near w (z32.map k) → k 'A' ≠ k 'C'

def appears (w : Word) := ∃ y, Near w y ∧ copiesAgree y

def extra (w y : Word) (i : Nat) :=
  y.length = w.length + 1 ∧ ∀ j, j ≠ i → atPos y j = atPos w (if j < i then j else j-1)

def missing (w y : Word) (i : Nat) :=
  w.length = y.length + 1 ∧ ∀ j, atPos y j = atPos w (if j < i then j else j+1)

def stable (w y : Word) (i : Nat) :=
  w.length = y.length ∧ ∀ j, j ≠ i → atPos y j = atPos w j

def swap (w y : Word) (i : Nat) :=
  w.length = y.length ∧ ∀ j, atPos y j =
    atPos w (if j = i then j+1 else if j = i+1 then i else j)

def alignedAt (w y : Word) (i : Nat) := extra w y i ∨ missing w y i ∨ stable w y i ∨ swap w y i

def meets (y : Word) :=
  atPos y 0 = atPos y 25 ∧ atPos y 1 = atPos y 31 ∧ atPos y 5 = atPos y 13

def withLink (link : Bool) (y : Word) :=
  meets y ∧ (link = true → atPos y 8 = atPos y 25)

end Zodiac.Whole
