import Zodiac.Linkage.Statements

namespace Zodiac.Search

open Linkage

def product {α : Type} (factor : α → Nat → Rat) (word : α) : Nat → Rat
  | 0 => 1
  | n+1 => product factor word n * factor word n

def Admissible {α : Type} (factor : α → Nat → Rat) :=
  ∀ w n, 0 ≤ factor w n ∧ factor w n ≤ 1

def Pruning {α : Type} (factor : α → Nat → Rat) (kept : α → Nat → Prop)
    (depth : Nat) (bound : Rat) :=
  (∀ w, kept w 0) ∧
    ∀ w n, n < depth → kept w n → ¬kept w (n+1) → product factor w (n+1) ≤ bound

def Global : Prop :=
  ∀ {α : Type} (factor : α → Nat → Rat) (kept : α → Nat → Prop) (depth : Nat)
    (bound : Rat) (winner : α), Admissible factor → Pruning factor kept depth bound →
    kept winner depth → bound < product factor winner depth →
    (∀ w, kept w depth → product factor w depth ≤ product factor winner depth) →
    ∀ w, product factor w depth ≤ product factor winner depth ∧
      (product factor w depth = product factor winner depth → kept w depth)

def MissingMass : Prop :=
  ∀ {α : Type} (remaining pruned : List α) (p : α → Rat) (cut : Rat),
    (∀ w ∈ pruned, 0 ≤ p w) → total (remaining ++ pruned) p = 1 →
    (↑(pruned.countP (fun w => decide (cut ≤ p w))) : Rat) * cut ≤ 1 - total remaining p

end Zodiac.Search
