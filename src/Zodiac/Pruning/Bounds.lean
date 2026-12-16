import Zodiac.Pruning.Completion

namespace Zodiac.Pruning

open Rotation Turns Covering Partial

def fixed (p : Spot) := z13 ++ signs (pins p)

def partialCost (s : Word) (f : Nat → Nat) (w : Schedule) (a : Char) (t : Word) :=
  cost w f a (retain s t)


def Feasible : Prop :=
  ∀ p : Spot, ∀ k : Key Char, ∀ b n : Nat,
    (∃ u, CoversAll u ∧ (∀ c ∈ fixed p, u.key c = k c) ∧ both breaks u ≤ b ∧ both skips u ≤ n) ↔
    (∃ w, Assigned w (fixed p) ∧ (∀ c ∈ fixed p, w.key c = k c) ∧
      both (partialCost (fixed p) (fun i => if i > 0 then 1 else 0)) w ≤ b ∧ both (partialCost (fixed p) id) w ≤ n)

end Zodiac.Pruning
