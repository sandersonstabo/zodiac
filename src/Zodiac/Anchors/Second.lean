import Zodiac.Anchors.Fills

namespace Zodiac.Anchors

open Rotation Clues Interior Partial Counting

def later (i : Nat) := place radians inches 4 (i-12)
def allLater := (List.range 16).map (fun j => later (j+12))
def inner (m : Mask) := (m.eraseIdx 8).eraseIdx 1

def WindowSet : Prop :=
  (∀ k : Key Char, Cycling k → k 'A' = 'A' → k 'M' = 'N' → ∀ m ∈ options,
    mismatches k m ≤ 2 → m ∈ allLater ∧ Matches k (inner m) ∧ k '[' = 'I') ∧
  (∀ m ∈ allLater, m ∈ options ∧
    ∃ k : Key Char, Cycling k ∧ k 'A' = 'A' ∧ k 'M' = 'N' ∧
      mismatches k outline ≤ 1 ∧ mismatches k m ≤ 2) ∧
  allLater.Nodup ∧ allLater.length = 16

def crosses := "ABCDEFGHIJKLMPQRSTUVWXYZ".toList

def alternative (x z : Char) := ['A',x,'M',z] ++ "OTONOIMAN".toList

def Alternative (w : Word) :=
  ∃ k : Key Char, Cycling k ∧ k 'E' ∈ alphabet ∧ k 'z' ∈ alphabet ∧ z13.map k = w ∧
    mismatches k outline ≤ 1 ∧ ∃ m ∈ options, mismatches k m ≤ 2

def Alternatives : Prop :=
  (∀ w, Alternative w ↔ ∃ x ∈ second, ∃ z ∈ crosses, w = alternative x z) ∧ Size Alternative 552

end Zodiac.Anchors
