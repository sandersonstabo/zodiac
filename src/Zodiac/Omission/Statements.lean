import Zodiac.Amend.Summary

namespace Zodiac.Omission

open Rotation Runs Counting Window Inverse Terms Projection Amend
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 38000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def more (u v : Word) :=
  v ∈ swaps u ∨ (∃ i < u.length, v = u.eraseIdx i) ∨
    ∃ i ≤ u.length, ∃ b ∈ Partial.alphabet, v = u.insertIdx i b

def edited (pad extend : Bool) (x : Word) :=
  nearby pad extend x ∨
    (∃ u, more angle u ∧ possible pad extend x u distance) ∨
    ∃ v, more distance v ∧ possible pad extend x angle v

def lessC := distance.eraseIdx 2
def lessH := distance.eraseIdx 3

def mid (k : Key Char) :=
  k 'A' = 'S' ∧ 'H' ∉ signs.map k ∧ 'O' ∉ signs.map k

def finalFive (extend : Bool) (k : Key Char) :=
  (k 'A' = 'L' ∨ k 'A' = 'O') ∧ k 'E' = 'I' ∧ k 'N' = 'N' ∧
  (k 'z' = 'C' ∨ k 'z' = 'H') ∧ k '0' = 'E' ∧ (extend = true → k 'K' = 'S')

def both (k : Key Char) := 'C' ∈ signs.map k ∧ 'H' ∈ signs.map k

def extra (pad extend : Bool) (k : Key Char) :=
  base pad extend k ∧ openD extend k ∧ (mid k ∨ (both k ∧ finalFive extend k))

def Outcome : Prop :=
  ∀ pad extend k, edited pad extend (z13.map k) ↔ nearby pad extend (z13.map k) ∨ extra pad extend k

def Reduction : Prop :=
  ∀ pad extend x, edited pad extend x ↔ nearby pad extend x ∨
    possible pad extend x angle lessC ∨ possible pad extend x angle lessH

def OmissionOnly : Prop :=
  ∀ pad extend x v, more distance v → possible pad extend x angle v →
    ¬ nearby pad extend x → v = lessC ∨ v = lessH

def ExtraShape : Prop :=
  ∀ pad extend k, edited pad extend (z13.map k) → ¬ nearby pad extend (z13.map k) →
    (mid k ∧ lone pad ⊆ signs.map k ∧ 'L' ∈ root k ∧ pad = false) ∨
    (both k ∧ finalFive extend k ∧ (k 'z' = 'C' → k 'K' = 'S'))

end Zodiac.Omission
