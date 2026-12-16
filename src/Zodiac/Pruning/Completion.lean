import Zodiac.Pruning.Statements

namespace Zodiac.Pruning

open Rotation Turns Partial

def Assigned (w : Schedule) (s : Word) :=
  z13 ⊆ s ∧ s ⊆ z13 ++ z32 ∧ w.deck.Nodup ∧ w.deck ⊆ s ∧ s ⊆ w.deck ∧
    Multiplicity.Upper w.key s

def cost (w : Schedule) (f : Nat → Nat) (a : Char) (t : Word) :=
  penalty f (wheel w a) (project w.key a t)

def Completes (w : Schedule) (s : Word) :=
  ∃ u, CoversAll u ∧ (∀ i ∈ s, u.key i = w.key i) ∧
    ∀ f, f 0 = 0 → ∀ a, ∀ t ∈ [z13,z32], cost u f a t = cost w f a (retain s t)

def Completion : Prop :=
  ∀ w s, Assigned w s → w.deck.length ≤ 22 → Completes w s

def Necessary : Prop :=
  ∀ u, CoversAll u → ∀ s, z13 ⊆ s → s ⊆ z13 ++ z32 →
    ∃ w, Assigned w s ∧ w.key = u.key ∧
      ∀ f, contracts f → ∀ a, ∀ t ∈ [z13,z32], cost w f a (retain s t) ≤ cost u f a t

end Zodiac.Pruning
