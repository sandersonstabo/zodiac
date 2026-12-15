import Zodiac.Clues.Statements
import Zodiac.Counting.Statements

namespace Zodiac.Placement

open Rotation Counting

abbrev Offset := Nat × Nat

def Fits (a b : Word) (p : Offset) :=
  p.1 + a.length + p.2 + b.length ≤ z32.length

def Reads (a b : Word) (p : Offset) (j : Key Char) :=
  ((z32.map j).drop p.1).take a.length = a ∧
  ((z32.map j).drop (p.1 + a.length + p.2)).take b.length = b

def Extends (a b : Word) (p : Offset) (k : Key Char) :=
  Fits a b p ∧ ∃ j : Key Char, (∀ c ∈ z13, j c = k c) ∧ Reads a b p j

def Universal (a b : Word) (p : Offset) := ∀ k, Extends a b p k

def Sharp (a b : Word) (n : Nat) :=
  Size (Universal a b) n ∧
  ∀ p, Universal a b p ↔ Extends a b p (fun _ => 'Z')

def Census : Prop :=
  Sharp "RADIANS".toList "INCHES".toList 17 ∧
  Sharp "INCHES".toList "RADIANS".toList 21

def Both : Prop :=
  ∀ k : Key Char, ∀ a b : Word,
    ((a,b) = ("RADIANS".toList,"INCHES".toList) ∨ (a,b) = ("INCHES".toList,"RADIANS".toList)) →
    ∃ j : Key Char, (∀ c ∈ z13, j c = k c) ∧ Clues.Units j a b

end Zodiac.Placement
