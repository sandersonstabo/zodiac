import Zodiac.Spelling.Example
import Zodiac.Partial.Statements
import Zodiac.Counting.Size

namespace Zodiac.Multiplicity

open Rotation Clues Partial Counting

def Enough (P : Word → Prop) (n : Nat) := ∃ Q, Size Q n ∧ ∀ y, Q y → P y

def Upper (k : Key Char) (s : Word) := ∀ i ∈ s, k i ∈ alphabet

def Output (w : Word) (m : Mask) (y : Word) :=
  ∃ l : Key Char, z13.map l = w ∧ Matches l m ∧ Cycling l ∧
    Upper l (z13 ++ z32) ∧ z32.map l = y

def repeats := "C9O".toList
def frozen (m : Mask) := z13 ++ signs m
def recurring (s : Word) := repeats.filter fun i => !s.contains i
def once (s : Word) := z32.filter fun i => !s.contains i && !repeats.contains i

def falling : Nat → Nat → Nat
  | _, 0 => 1
  | n, j+1 => n * falling (n-1) j

def lower (s : Word) := falling 9 (recurring s).length * 17^(once s).length

def Regular : Prop :=
  ∀ p ∈ Spelling.Example.trials, ∀ k : Key Char,
    Upper k z13 → Cycling k → Matches k p.mask →
    Enough (Output (z13.map k) p.mask) 8538327107784

def Variable : Prop :=
  ∀ (m : Mask), values m ⊆ "RADINSCHE".toList →
    ∀ k : Key Char, Upper k z13 → Cycling k → Matches k m →
    Enough (Output (z13.map k) m) (lower (frozen m))

def Control : Prop :=
  Enough (Output Spelling.Example.printed Spelling.Example.target.mask) 8538327107784

end Zodiac.Multiplicity
