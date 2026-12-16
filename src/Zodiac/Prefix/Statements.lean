import Zodiac.Precedence.Statements

namespace Zodiac.Prefix

open Clues Turns Precedence

def anchored (w : Schedule) (a b : List String) (r i : Nat) :=
  CoversAll w ∧ Matches w.key Anchors.pins ∧ complete w.key a b r i

def can (x y : Char) (budget : Nat) :=
  ∃ w a b r i, anchored w a b r i ∧ w.key 'E' = x ∧ w.key '[' = y ∧ both skips w ≤ budget

def starts (a : List String) (r : Nat) :=
  (a = ["FIVE"] ∧ r = 0) ∨ (a = ["SIX"] ∧ r = 1)

def Forced : Prop :=
  ∀ w a b r i, anchored w a b r i → both skips w ≤ 4 →
  starts a r ∧ 14 ≤ i ∧ 18 ≤ i+(numeral b).length+1 ∧ i+(numeral b).length+1 ≤ 23 ∧
  w.key '[' = 'I' ∧ w.key 'E' ≠ 'O' ∧ (both skips w ≤ 3 → w.key 'E' ∉ ['A','I','M','N'])

def Four : Prop :=
  ∀ x ∈ Partial.alphabet, ∀ y ∈ Partial.alphabet, can x y 4 ↔ y = 'I' ∧ x ≠ 'O'

def Three : Prop :=
  ∀ x ∈ Partial.alphabet, ∀ y ∈ Partial.alphabet, can x y 3 ↔ y = 'I' ∧ x ∉ ['A','I','M','N','O']

def Totals : Prop :=
  Counting.Size (fun p : Char × Char => can p.1 p.2 4) 25 ∧
  Counting.Size (fun p : Char × Char => can p.1 p.2 3) 21

end Zodiac.Prefix
