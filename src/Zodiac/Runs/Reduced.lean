import Zodiac.Runs.Statements

namespace Zodiac.Runs

open Rotation

def reduced {α : Type} [DecidableEq α] (k : Key α) :=
  simple k ∧ ∀ v, Common (project k v z13.eraseDups) (project k v z32)

def TwelveSites : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α), reduced k →
  (∀ i j, run k i j 12 → j = 14 ∧ i < 2) ∧
  (∀ i j n, run k i j n → n ≤ 12) ∧
  ¬ (run k 0 14 12 ∧ run k 1 14 12)

def BothSites : Prop :=
  ∀ i < 2, ∃ k, alphabetic k ∧ reduced k ∧ run k i 14 12

def span (i j n : Nat) :=
  ∃ k, alphabetic k ∧ reduced k ∧ run k i j n

end Zodiac.Runs
