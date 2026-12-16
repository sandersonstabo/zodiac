import Zodiac.Turns.Statements

namespace Zodiac.Pruning

open Rotation Turns

def penalty (f : Nat → Nat) (r s : Word) := ((gaps r s).map f).sum

def contracts (f : Nat → Nat) :=
  (∀ i j, i ≤ j → f i ≤ f j) ∧ (∀ i j, f (i+j) ≤ f i + f j)

def Projection : Prop :=
  ∀ r s : Word, r.Nodup → s ⊆ r → ∀ p : Char → Bool, ∀ f, contracts f →
    penalty f (r.filter p) (s.filter p) ≤ penalty f r s

def Costs : Prop :=
  ∀ r s : Word, r.Nodup → s ⊆ r → ∀ p : Char → Bool,
    let old := gaps r s
    let new := gaps (r.filter p) (s.filter p)
    new.sum ≤ old.sum ∧ (new.filter (· > 0)).length ≤ (old.filter (· > 0)).length

end Zodiac.Pruning
