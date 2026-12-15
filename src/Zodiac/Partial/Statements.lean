import Zodiac.Clues.Masks

namespace Zodiac.Partial

open Rotation Clues

def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

def signs (m : Mask) := m.map Prod.fst
def values (m : Mask) := m.map Prod.snd

def fiber (m : Mask) (a : Char) := signs (m.filter fun p => p.2 == a)

def Compatible (m : Mask) :=
  ∀ a, Common (retain (fiber m a) z13) (retain (fiber m a) z32)

def Realized (m : Mask) :=
  ∃ k : Key Char, Cycling k ∧ Matches k m ∧
    ∀ c, c ∉ signs m → k c ∈ alphabet

def Criterion : Prop :=
  ∀ m : Mask, (signs m).Nodup → z13 ⊆ signs m → m.length ≤ 23 →
    (Realized m ↔ Compatible m)

def Deletions : Prop :=
  ∀ (k : Key Char) (m : Mask) (n : Nat), mismatches k m ≤ n ↔
    ∃ s : Mask, s.Sublist m ∧ s.length = m.length - n ∧ Matches k s

end Zodiac.Partial
