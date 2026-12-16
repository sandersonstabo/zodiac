import Zodiac.Turns.Statements
import Zodiac.Counting.Statements

namespace Zodiac.Turns

open Covering Rotation Partial Counting

def few (x y : Char) (p : Spot) :=
  ∃ w : Schedule, Exact w x y p ∧ both skips w ≤ 4

def enough (x y : Char) := ∃ p, few x y p

def free (x y : Char) := (x = 'I' ∨ y = 'I') ∧ x ≠ 'O' ∧ y ≠ 'O' ∧ y ≠ 'N'

def earlier (x y : Char) (p : Spot) := p.1 = 5 ∧ y = 'I' ∧ x ≠ 'O' ∧
    (p.2 ∈ [15,16,17,18,19,20,21] ∨ (p.2 = 22 ∧ x = 'S') ∨ (p.2 = 23 ∧ x = 'E'))

def later (x y : Char) (p : Spot) := p.1 = 24 ∧ x = 'I' ∧ y ≠ 'O' ∧ y ≠ 'N' ∧
    p.2 ∈ [11,12,15,16,17,18]

def Spots : Prop :=
  ∀ x ∈ alphabet, ∀ y ∈ alphabet, ∀ p, few x y p ↔ earlier x y p ∨ later x y p

def rare (x y : Char) (p : Spot) :=
  ∃ w : Schedule, Exact w x y p ∧ both skips w ≤ 3

def best (x y : Char) (p : Spot) := earlier x y p ∧ x ∉ ['A','M','N'] ∧ (p.2 = 21 → x ≠ 'S')

def Three : Prop :=
  ∀ x ∈ alphabet, ∀ y ∈ alphabet, ∀ p, rare x y p ↔ best x y p

def Necessary : Prop :=
  ∀ x y p, few x y p → (p.1 = 5 ∧ y = 'I' ∨ p.1 = 24 ∧ x = 'I') ∧ x ≠ 'O' ∧ y ≠ 'O' ∧ y ≠ 'N'

def Criterion : Prop :=
  ∀ x ∈ alphabet, ∀ y ∈ alphabet, enough x y ↔ free x y

def Count : Prop :=
  Size (fun p : Char × Char => p.1 ∈ alphabet ∧ p.2 ∈ alphabet ∧ enough p.1 p.2) 48

end Zodiac.Turns
