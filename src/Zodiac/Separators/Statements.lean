import Zodiac.Rotation.Statements
import Zodiac.Clues.Masks

namespace Zodiac.Separators

open Rotation Clues

def strip (c : Char) (xs : Word) : Word := xs.filter (· != c)

def apart {α : Type} (c : Char) (k : Key α) : Key (Option α) :=
  fun d => if d = c then none else some (k d)

def Reduced {α : Type} [DecidableEq α] (c : Char) (k : Key α) :=
  ∀ a, Common (project k a (strip c z13)) (project k a (strip c z32))

def Private : Prop :=
  ∀ {α : Type} [DecidableEq α] (c : Char) (k : Key α), Cycling (apart c k) ↔ Reduced c k

def Name (w : Word) : Prop :=
  ∃ k : Key Char, (strip '0' z13).map k = w

def Shape (w : Word) :=
  ∃ a b c d e f g : Char, w = [a,b,c,d,e,f,g,c,a,f]

def Characterization : Prop := ∀ w, Name w ↔ Shape w

def frame : Mask := (z32.drop 6).zip "RADIANS".toList

def tail (start : Nat) : Mask := (z32.drop start).zip "INCHES".toList

def Spaces (k : Key Char) : Prop :=
  ∀ c ∈ z13 ++ z32, (k c = ' ' ↔ c = '0') ∧ (k c = '_' ↔ c = 'O')

def Pattern : Prop :=
  ∀ k : Key Char, Matches k frame →
    ∃ b c d e : Char, (strip '0' z13).map k = ['D',b,c,d,e,'I','A',c,'D','I']

def FramedCost (n : Nat) : Prop :=
  (∀ k : Key Char, Cycling k → Matches k frame →
    ∀ i, 14 ≤ i → i ≤ 26 → n ≤ mismatches k (tail i)) ∧
  ∃ k : Key Char, Cycling k ∧ Spaces k ∧ Matches k frame ∧
    ∃ i, 14 ≤ i ∧ i ≤ 26 ∧ mismatches k (tail i) = n

def MissingI : Prop :=
  ∀ k : Key Char, Cycling k → Matches k frame →
    ∀ i, 14 ≤ i → i ≤ 26 → k (z32.getD i ' ') ≠ 'I'

def EveryStart : Prop :=
  ∀ i, 14 ≤ i → i ≤ 26 →
    (∃ k : Key Char, Cycling k ∧ Spaces k ∧ Matches k frame ∧ mismatches k (tail i) = 1) ∧
    ∃ k : Key Char, Spaces k ∧ Matches k frame ∧ Matches k (tail i)

end Zodiac.Separators
