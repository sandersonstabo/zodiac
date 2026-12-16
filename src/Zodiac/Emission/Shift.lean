import Zodiac.Emission.Commutation

namespace Zodiac.Emission

open Counting

def offset (m a b : Nat) := (m + b - a) % m

def aligned (m i j : Nat) (pairs : List (Nat × Nat)) (shift : Nat) :=
  shift < m ∧ (i + shift) % m = j ∧
    ∀ p ∈ pairs, (p.1 + shift) % m = p.2

def equalGaps (m i j : Nat) (pairs : List (Nat × Nat)) :=
  ∀ p ∈ pairs, offset m i p.1 = offset m j p.2

def Phases : Prop :=
  ∀ (m i j : Nat) (pairs : List (Nat × Nat)), i < m → j < m →
    (∀ p ∈ pairs, p.1 < m ∧ p.2 < m) →
    Size (aligned m i j pairs)
      (@ite Nat (equalGaps m i j pairs) (Classical.propDecidable _) 1 0)

def ASlot : Prop :=
  ∀ m i j, i < m → j < m → ∀ d, d < m →
    ((i + d) % m = j ↔ d = offset m i j)

end Zodiac.Emission
