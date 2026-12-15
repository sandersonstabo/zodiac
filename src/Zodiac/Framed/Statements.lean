import Zodiac.Separators.Statements
import Zodiac.Partial.Statements

namespace Zodiac.Framed

open Rotation Clues Partial Separators

structure Reading where
  e : Char
  n : Char
  z : Char
  k : Char
deriving DecidableEq

def inputs (w : Reading) := [w.e,w.n,w.z,w.k]

def word (w : Reading) : Word := ['D',w.e,w.n,w.z,w.k,'I','A',w.n,'D','I']

def signLetters (f : Key Char) : Prop :=
  ∀ c ∈ z13 ++ z32, c ≠ '0' → c ≠ 'O' → f c ∈ alphabet

def Carries (f : Key Char) (w : Reading) : Prop :=
  Cycling f ∧ Spaces f ∧ signLetters f ∧ Matches f frame ∧
    (strip '0' z13).map f = word w

def FitsAt (w : Reading) (n i : Nat) :=
  ∃ f : Key Char, Carries f w ∧ mismatches f (tail i) ≤ n

def Possible (w : Reading) (n : Nat) := ∃ i, 14 ≤ i ∧ i ≤ 26 ∧ FitsAt w n i

def Base (w : Reading) :=
  w.n ∉ "RADNS".toList ∧ w.e ≠ w.n ∧ 'I' ∉ [w.e,w.z,w.k]

def Early (w : Reading) := w.n ∉ "CHE".toList

def LastC (w : Reading) :=
  w.n = 'C' ∧ w.z = 'C' ∧ w.k ≠ 'S' ∧ (w.e ∈ "NHE".toList → w.e ≠ w.k)

def LastH (w : Reading) := w.n = 'H' ∧ w.z = 'H' ∧ w.e = 'N'

def LastE (w : Reading) := w.n = 'E' ∧ w.z = 'E' ∧ w.e = 'C' ∧ w.k ≠ 'N'

def Exception (w : Reading) (i : Nat) :=
  (i = 26 ∧ LastC w) ∨ (i = 25 ∧ LastH w) ∨ (i = 24 ∧ LastE w)

def Quick (w : Reading) := Early w ∨ LastC w ∨ LastH w ∨ LastE w

def ExceptionalStart : Prop :=
  ∀ w, inputs w ⊆ alphabet → ¬Early w → ∀ i, 14 ≤ i → i ≤ 26 →
    (FitsAt w 1 i ↔ Base w ∧ Exception w i)

def Classification : Prop :=
  ∀ w, inputs w ⊆ alphabet →
    ((∃ f, Carries f w) ↔ Base w) ∧
    (Possible w 2 ↔ Base w) ∧
    (Possible w 1 ↔ Base w ∧ Quick w) ∧
    (FitsAt w 1 14 ↔ Base w ∧ Early w) ∧
    ¬Possible w 0

def Beginning (w : Reading) (a : Char) :=
  ∃ f : Key Char, Carries f w ∧ Matches f (tail 14).tail ∧ f (z32.getD 14 ' ') = a

def InitialLetters : Prop :=
  ∀ w, inputs w ⊆ alphabet → ∀ a, Beginning w a ↔
    Base w ∧ Early w ∧ a ∈ alphabet ∧ a ≠ 'D' ∧ a ≠ 'I' ∧ a ≠ w.n

end Zodiac.Framed
