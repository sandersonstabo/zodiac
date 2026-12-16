import Zodiac.Interior.Statements

namespace Zodiac.Anchors

open Rotation Clues Interior

def pins : Mask :=
  ((z13.drop 3).zip "NOT".toList) ++ ((z13.drop 10).zip "MAN".toList)

def outline : Mask := (z13.zip "A?MNOTONO?MAN".toList).filter (fun p => p.2 != '?')

def proposal : Mask := z13.zip "AIMNOTONORMAN".toList

def Budget (short : Mask) (s l : Nat) :=
  ∃ k : Key Char, Cycling k ∧ mismatches k short ≤ s ∧
    ∃ m ∈ options, mismatches k m ≤ l

def Barriers : Prop :=
  ∀ k : Key Char, Cycling k → ∀ m ∈ options,
    (k 'A' = 'A' → 1 ≤ mismatches k m) ∧
    (k 'M' = 'N' → 2 ≤ mismatches k m) ∧
    (k 'A' = 'A' → k 'E' = 'I' → 2 ≤ mismatches k m) ∧
    (k 'A' = 'A' → k 'M' = 'N' → k '[' = 'R' → 3 ≤ mismatches k m)

def Six : Prop := ∀ s l, Budget pins s l ↔ 1 ≤ s ∧ 2 ≤ s + l

def Eleven : Prop :=
  ∀ s l, Budget outline s l ↔ 1 ≤ s ∧ 3 ≤ s + l ∧ 4 ≤ s + 2*l

def Thirteen : Prop := ∀ s l, Budget proposal s l ↔ 1 ≤ s ∧ 4 ≤ s + l

end Zodiac.Anchors
