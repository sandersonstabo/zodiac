import Zodiac.Slots.Absence
import Zodiac.Rotation.Exclusions
import Zodiac.Partial.Statements

namespace Zodiac.Runs

open Rotation

abbrev Site := Nat × Nat

def left (i : Nat) := z13.getD i ' '
def right (j : Nat) := z32.getD j ' '

def link {α : Type} (k : Key α) (i j : Nat) := k (left i) = k (right j)

def run {α : Type} (k : Key α) (i j n : Nat) : Prop :=
  i+n ≤ 13 ∧ j+n ≤ 32 ∧ ∀ t < n, link k (i+t) (j+t)

def sites : List Site :=
  [(0,7),(0,9),(0,28),(1,6),(1,8),(1,27),(2,7),(2,9),(9,8),(9,27),(10,7),(11,7),(11,8)]

def trios : List Site := [(0,7),(1,6),(1,8),(10,7)]

def equalPair {α : Type} (k : Key α) (s : Site) :=
  link k s.1 s.2 ∧ link k (s.1+1) (s.2+1)

instance {α : Type} [DecidableEq α] (k : Key α) (s : Site) : Decidable (equalPair k s) := by
  unfold equalPair link
  infer_instance

def hits {α : Type} [DecidableEq α] (k : Key α) := sites.filter (fun s => decide (equalPair k s))

def simple {α : Type} (k : Key α) := ∀ a ∈ z13, ∀ b ∈ z13, k a = k b → a = b

def alphabetic (k : Key Char) := ∀ a ∈ z13 ++ z32, k a ∈ Partial.alphabet

def starts {α : Type} (k : Key α) := k 'A' = k 'E' ∧ k 'A' ≠ k 'N' ∧ k 'A' ≠ k 'z' ∧ k 'N' ≠ k 'z'

def Limits : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α), Cycling k →
  (∀ i j, run k i j 2 ↔ (i,j) ∈ hits k) ∧
  (∀ i j, run k i j 3 → (i,j) ∈ trios) ∧
  (∀ i j, run k i j 4 → (i,j) = (0,7) ∧ starts k) ∧
  (∀ i j n, run k i j n → n ≤ 4) ∧
  (simple k → ∀ i j, run k i j 2 ↔ (i,j) = (11,8))

def Attained : Prop :=
  (∀ s ∈ sites, ∃ k, alphabetic k ∧ Cycling k ∧ run k s.1 s.2 2) ∧
  (∀ s ∈ trios, ∃ k, alphabetic k ∧ Cycling k ∧ run k s.1 s.2 3) ∧
  (∃ k, alphabetic k ∧ Cycling k ∧ run k 0 7 4) ∧
  (∃ k, alphabetic k ∧ Cycling k ∧ simple k)

def masks : List (List Nat) := [
  [],[0],[1],[2],[4],[5],[7],[8],[9],[10],[11],
  [1,5],[1,9],[1,10],[1,11],[2,8],[3,10],[4,7],[6,10],[7,8],[5,11],
  [0,4,8],[1,3,10],[1,5,11],[2,6,10],[3,6,10],
  [0,4,7,8],[2,3,6,10]]

def decode (xs : List Nat) : List Site := (xs.map fun i => sites.getD i (0,0)) ++ [(11,8)]

def families := masks.map decode

def Classification : Prop :=
  families.Nodup ∧ families.length = 28 ∧
  (∀ {α : Type} [DecidableEq α] (k : Key α), Cycling k → hits k ∈ families) ∧
  (∀ f ∈ families, ∃ k, alphabetic k ∧ Cycling k ∧ hits k = f) ∧
  (∀ f ∈ families, f.length ≤ 5) ∧
  families.filter (fun f => f.length == 5) = [decode [0,4,7,8],decode [2,3,6,10]]

end Zodiac.Runs
