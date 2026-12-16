import Zodiac.Intervals.Statements

namespace Zodiac.Intervals

open Counting Profiles

def upright := singletons.filter fun i =>
  "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList.contains (z32.getD i ' ')

def panel (s : Cells) := Pick upright 3 s

def expandSites (s : Cells) : Cells := 7 :: 28 :: s

def printed : Cells := [8,9,26]

def coverage (s : Cells) (p : Location) :=
  (s.filter fun j => decide ((p.1 ≤ j ∧ j < p.1+10) ∨ (p.2 ≤ j ∧ j < p.2+9))).length

def guarantee (s : Cells) (m : Nat) :=
  ∀ p : Location, pair 10 9 p → m ≤ coverage s p

def level (s : Cells) (m : Nat) := guarantee s m ∧ ¬guarantee s (m+1)

abbrev Rating := Nat × Nat

def earns (s : Cells) (v : Rating) :=
  level (expandSites s) v.1 ∧ Size (outside (expandSites s)) v.2

def noWorse (t s : Cells) :=
  ∃ u v, earns t u ∧ earns s v ∧ v.1 ≤ u.1 ∧ v.2 ≤ u.2

def cutoff (s : Cells) (k : Nat) := Size (fun t => panel t ∧ noWorse t s) k

def ComparePrinted : Prop :=
  Size panel 455 ∧ panel printed ∧ earns printed (2,38) ∧
  cutoff printed 3 ∧ Size (fun s => panel s ∧ ∃ k, k ≤ 3 ∧ cutoff s k) 9

end Zodiac.Intervals
