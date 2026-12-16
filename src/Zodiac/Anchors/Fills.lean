import Zodiac.Anchors.Choice
import Zodiac.Covering.Statements
import Zodiac.Counting.Statements

namespace Zodiac.Anchors

open Rotation Clues Counting Partial

def span (x y : Char) : Mask := outline ++ [('E',x),('[',y)]

def ordinary (x y : Char) (p : Covering.Spot) :=
  p ∈ Covering.spots ∧ ∃ k : Key Char, Matches k (span x y) ∧ Matches k (Covering.pins p)

def number (x y : Char) : Nat :=
  38 +
    (if x = 'E' then 6 else if x = 'I' then 9 else if x = 'N' then 7 else if x = 'S' then 11 else 0) +
    (if y = 'I' then 7 else if y = 'S' then 13 else 0) +
    (if y = 'S' then (if x = 'S' then 2 else if x ∈ ['E','N','I'] then 1 else 0)
     else if y = 'I' ∧ x ∈ ['E','S'] then 1 else 0)

def Ordinary : Prop :=
  (∀ x y, Size (ordinary x y) (number x y)) ∧ Size (ordinary 'I' 'R') 47 ∧
    Size (fun p => ∃ x y, ordinary x y p) 98 ∧ Size (fun p => ∀ x y, ordinary x y p) 38

def second := "ABCDEFGHIJKLPQRSTUVWXYZ".toList

def best (x y : Char) : Nat :=
  if x ∈ completions ∧ y = 'R' ∨ x ∈ second ∧ y = 'I' then 3
  else if x ∈ ['M','O'] ∧ y ∉ ['I','R'] then 5 else 4

def Attained (x y : Char) (n : Nat) :=
  ∃ k : Key Char, Cycling k ∧ ∃ m ∈ Interior.options, mismatches k (span x y) + mismatches k m ≤ n

def Classification : Prop :=
  ∀ x ∈ alphabet, ∀ y ∈ alphabet, ∀ n, Attained x y n ↔ best x y ≤ n

def Spectrum : Prop :=
  Size (fun p : Char × Char => p.1 ∈ alphabet ∧ p.2 ∈ alphabet ∧ best p.1 p.2 = 3) 44 ∧
  Size (fun p : Char × Char => p.1 ∈ alphabet ∧ p.2 ∈ alphabet ∧ best p.1 p.2 = 4) 584 ∧
  Size (fun p : Char × Char => p.1 ∈ alphabet ∧ p.2 ∈ alphabet ∧ best p.1 p.2 = 5) 48

end Zodiac.Anchors
