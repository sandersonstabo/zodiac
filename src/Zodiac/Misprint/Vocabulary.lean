import Zodiac.Misprint.Implications

namespace Zodiac.Misprint

def OnlyE : Prop :=
  ∀ p, layout p → ∀ f k, Realized p f k →
    ∀ i ∈ long, k (f i) = 'E' ↔ i = 17 + p.2

def Duplicate (f : Copy) (k : Key Char) (l : Char) :=
  ∃ i ∈ long, ∃ j ∈ long, i ≠ j ∧ f i = f j ∧ k (f i) = l

def MissingSigns : Prop :=
  ∀ p, layout p → ∀ f k, Realized p f k →
    ¬Duplicate f k 'D' ∧ (¬Duplicate f k 'F' ∨ ¬Duplicate f k 'M')

def You (f : Copy) (k : Key Char) :=
  k (f 19) = 'Y' ∧ k (f 20) = 'O' ∧ k (f 21) = 'U'

def Continuation : Prop :=
  (∀ p, layout p → ∀ f k, Realized p f k → You f k →
    (p = (15,23) ∨ p = (16,23)) ∧ k (f 14) = 'H' ∧ k (f 27) = 'Y' ∧
      k (f 22) = 'A' ∧ k (f 23) = 'N' ∧ k (f 42) = 'R') ∧
    ∀ r ∈ [15,16], ∃ f k, Realized (r,23) f k ∧ Within f k ∧ You f k ∧ k (f 24) = 'D'

end Zodiac.Misprint
