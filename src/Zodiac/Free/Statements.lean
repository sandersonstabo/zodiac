import Zodiac.Only.Predictions
import Zodiac.Counting.Statements

namespace Zodiac.Free

open Rotation Clues Covering Turns Partial Counting

def starts := [15,16,17,18,19,20]
def stock := z13 ++ z32
def marks (r : Nat) := Only.form 'I' ++ pins (r,9)
def restricted := ['I','N','M','O','S']

def reserve (r : Nat) (c a : Char) :=
  a ∈ restricted → (c,a) ∈ marks r ∨ (a = 'S' ∧ c = 'k' ∧ r ≠ 20)

def conforms (k : Key Char) (r : Nat) :=
  r ∈ starts ∧ Multiplicity.Upper k stock ∧ Matches k (marks r) ∧
  (∀ c ∈ stock, reserve r c (k c)) ∧ k 'C' ≠ 'A' ∧ k 'C' ≠ 'T' ∧ k '9' ≠ 'T' ∧
  ∀ c ∈ ['L','P','W'], k c ≠ k 'C'

def realizes (k : Key Char) (r : Nat) := ∃ deck, Only.holds ⟨k,deck⟩ (r,9)

def full (r : Nat) (s : Word) := ∃ k, realizes k r ∧ z32.map k = s

def ExactRule : Prop := ∀ k r, realizes k r ↔ conforms k r

def Individual : Prop :=
  ∀ r ∈ starts, Size (full r) (if r = 20 then 147116550227732820 else 120456801622080000)

def Total : Prop :=
  Size (fun t => ∃ p w, Only.holds w p ∧ z32.map w.key = t) 749400558338132820

end Zodiac.Free
