import Zodiac.Retention.Period
import Zodiac.Grammar.Statements
import Zodiac.Whole.Statements

namespace Zodiac.LastRow

open Rotation Grammar
open Inverse (atPos)

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 4096

variable {v w x y z t : Word} {a b c d : Char} {k : Key Char} {f g : Bool} {i j n : Nat}

def suffix := "ALONGTHERADIANS".toList
def zero := "HALFARADIANZEROIN".toList
def half := "HALFRADIANANDANIN".toList

def orient (b : Bool) (w : Word) := if b then w.reverse else w

def top (f : Bool) := orient f (z32.take 17)
def bottom (g : Bool) := orient g (z32.drop 17)
def tape (f g : Bool) := top f ++ bottom g

def spins {α : Type} [DecidableEq α] (s : Word) (k : Key α) :=
  ∀ a, ∃ v, v.Nodup ∧ Fragment v (project k a s)

def EndExclusion : Prop :=
  ∀ r, r.Perm (z32.take 17) → ∀ (k : Key Char), spins (r ++ bottom true) k →
    k '9' ≠ k 'j' ∧ k '9' ≠ k 'F'

def numerals : List Expr := (List.range 101).map fun m => (toString m, m != 1)

def quantities (d : Bool) :=
  choices (if d then "AN" else "A") ++ numerals

def pieces (d : Bool) := (quantities d).flatMap fun q =>
  let u := term d q
  if d then [u,q.1.toList ++ "IN".toList,q.1.toList ++ "IN.".toList] else [u]

def middle := ["","AND","PLUS","&","+"].map String.toList

def source (w : Word) :=
  w.length = 17 ∧ ∃ d : Bool, ∃ a ∈ pieces d, ∃ s ∈ middle, ∃ b ∈ pieces (!d), w = a ++ s ++ b

def exact (w : Word) (f g : Bool) := ∃ k : Key Char, (tape f g).map k = w ++ suffix

def near (w : Word) (f g : Bool) (k : Key Char) :=
  ∃ i, Whole.stable (w++suffix) ((tape f g).map k) i

def Classification : Prop :=
  ∀ w, source w → ∀ f g, exact w f g ↔
    f = false ∧ g = true ∧ (w = zero ∨ w = half)

def Examples : Prop := source zero ∧ source half ∧ exact zero false true ∧ exact half false true

def Relaxed : Prop :=
  ∀ w, source w → ∀ f g (k : Key Char), near w f g k → ¬ spins (tape f g) k

def Pins : Prop :=
  ∀ w, source w → ∀ f g (k : Key Char), (tape f g).map k = w ++ suffix →
    (w = zero ∧ k 'A' = 'I' ∧ k 'E' = 'T' ∧ k 'z' = 'N' ∧ k 'M' = 'A' ∧ k '[' = 'D') ∨
    (w = half ∧ k 'A' = 'A' ∧ k 'E' = 'T' ∧ k 'z' = 'N' ∧ k 'M' = 'N' ∧ k '[' = 'I')

end Zodiac.LastRow
