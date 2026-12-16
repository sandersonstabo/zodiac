import Zodiac.Runs.Lengths

namespace Zodiac.Runs

open Rotation

def release {α : Type} [DecidableEq α] (k : Key α) (a : α) (x y : Word) (atCut : Nat) :=
  ∃ c, c.Nodup ∧ Fragment c (project k a (x.take atCut)) ∧
    Fragment c (project k a (x.drop atCut)) ∧ Fragment c (project k a y)

def regularExcept {α : Type} [DecidableEq α] (k : Key α) (a : α) :=
  ∀ b, b ≠ a → Common (project k b z13) (project k b z32)

def reset {α : Type} [DecidableEq α] (k : Key α) (a : α) (short : Bool) (atCut : Nat) :=
  regularExcept k a ∧
  if short then atCut ≤ 13 ∧ release k a z13 z32 atCut else atCut ≤ 32 ∧ release k a z32 z13 atCut

def repair {α : Type} [DecidableEq α] (k : Key α) (atCut : Nat) (mark : Char) :=
  ∀ a, Common (project k a (z13.take atCut ++ mark :: z13.drop atCut)) (project k a z32)

def fivePattern {α : Type} (k : Key α) :=
  let a := k 'A'
  let b := k 'E'
  let c := k 'N'
  let d := k '0'
  let e := k 'K'
  z13.map k = [a,b,c,a,d,e,d,d,d,c,c,a,d] ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e

def OneBreak : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α) a short t, reset k a short t →
    (∀ i j, run k i j 5 → i = 1 ∧ j = 6 ∧ a = k '0' ∧ short = true ∧
      (t = 5 ∨ t = 6) ∧ fivePattern k) ∧
    (∀ i j n, run k i j n → n ≤ 5)

def OneSkip : Prop :=
  (∀ {α : Type} [DecidableEq α] (k : Key α) t c, t ≤ 13 → repair k t c →
    ∀ i j, run k i j 5 → i = 1 ∧ j = 6 ∧ c = 'M' ∧ (t = 5 ∨ t = 6) ∧ fivePattern k) ∧
  ∀ merge : Bool, ∃ k, alphabetic k ∧ run k 1 6 5 ∧ (k 'E' = k 'K' ↔ merge = true) ∧
    repair k 5 'M' ∧ repair k 6 'M'

end Zodiac.Runs
