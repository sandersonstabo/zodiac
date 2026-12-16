import Zodiac.Runs.Eleven
import Zodiac.Runs.Lengths

namespace Zodiac.Runs

open Rotation

def shortFits (k : Key Char) (p : SizeProfile) :=
  ∀ b, ∃ w : Word, w.Nodup ∧ w.length = p b ∧ Fragment w (project k b z13)

def robust (k : Key Char) := shortFits k early ∧ shortFits k late

def locked (k : Key Char) :=
  k 'N' = 'L' ∧ k 'K' = 'L' ∧ k '[' = 'L' ∧
  [k 'A', k '0', k 'M'].Nodup ∧ [k 'A', k '0', k 'M'] ⊆ "CGMV".toList ∧
  (∀ x ∈ [k 'E', k 'z'], x ∈ "ABCDEFGHILMNOPRSTUVWY".toList ∧ x ∉ [k 'A', k '0', k 'M', 'L']) ∧
  (k 'E' = k 'z' → k 'E' ∈ "ADEINORST".toList)

def RobustThree : Prop :=
  ∀ (k : Key Char), alphabetic k → Cycling k → robust k →
    (∀ i j, run k i j 3 → (i,j) = (10,7) ∧ locked k) ∧ (∀ i j n, run k i j n → n ≤ 3)

def Sizes (x : Char) (n : Nat) := early x = n ∧ late x = n

def sameLength (w : Word) (n : Nat) :=
  ∀ c : Word, c.Nodup → Fragment c w → c.length = n

end Zodiac.Runs
