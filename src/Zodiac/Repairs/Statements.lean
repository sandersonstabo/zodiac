import Zodiac.Interior.Statements

namespace Zodiac.Repairs

open Rotation Clues Interior

def total (xs : Word) :=
  ((radians ++ inches).filter (fun a => xs.contains a)).length

def floor (k : Key Char) := total [k '0']

def ceiling (k : Key Char) := total (repeated.map k)

def Completion (k j : Key Char) := Cycling j ∧ ∀ i ∈ z13, j i = k i

def Exact (k : Key Char) (n : Nat) :=
  (∀ j, Completion k j → ∀ m ∈ options, n ≤ mismatches j m) ∧
  ∃ j, Completion k j ∧ ∃ m ∈ options, mismatches j m = n

def Interval : Prop :=
  ∀ k : Key Char, Extendable k →
    (∀ j, Completion k j → ∀ m ∈ options, floor k ≤ mismatches j m) ∧
    (∃ j, Completion k j ∧ ∃ p ∈ plans, p.mask ∈ options ∧
      ∀ q ∈ p.mask, j q.1 = q.2 ↔ q.2 ∉ repeated.map k) ∧
    (∃ j, Completion k j ∧ ∃ m ∈ options, mismatches j m = ceiling k) ∧
    ceiling k ≤ 8

def Circle : Prop :=
  ∀ k : Key Char, Extendable k → (∀ i ∈ "ANM".toList, k i ∉ labels) →
    Exact k (floor k)

def Saturated : Prop :=
  ∀ k : Key Char, ceiling k = 8 ↔ "AINS".toList ⊆ repeated.map k

def Sharp : Prop :=
  ∃ k : Key Char, z13.map k = "AONDIVISIDNAS".toList ∧ Exact k 8

def Example : Prop :=
  ∃ k : Key Char, z13.map k = "ONTHEDEFEATOF".toList ∧ Exact k 1 ∧
    ∀ j, Completion k j → ∀ s ∈ z32, j s ≠ 'E'

end Zodiac.Repairs
