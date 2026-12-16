import Zodiac.Turns.Statements
import Zodiac.Anchors.Statements

namespace Zodiac.Only

open Rotation Clues Partial Covering Turns

def target := z13.zip "IAMNOTONLYMAN".toList

def form (a : Char) : Mask :=
  [('A',a),('E','A'),('N','M'),('z','N'),('0','O'),('K','T'),('M','N'),('[','Y')]

def possible (w : Schedule) (p : Spot) :=
  CoversAll w ∧ p ∈ spots ∧ Matches w.key (pins p) ∧ mismatches w.key target ≤ 2

def low (p : Spot) :=
  ∃ w, possible w p ∧ both skips w ≤ 4

def Nearest : Prop :=
  ∀ k, 2 ≤ mismatches k target ∧
   (mismatches k target = 2 ↔ Matches k (form 'A') ∨ Matches k (form 'I'))

def Forced : Prop :=
  ∀ p w, possible w p → both skips w ≤ 4 →
    Matches w.key (form 'I') ∧ p.2 = 9 ∧ 15 ≤ p.1 ∧ p.1 ≤ 20 ∧
    both skips w = 4 ∧ 3 ≤ both breaks w

def Places : Prop :=
  (∀ p, low p ↔ p.2 = 9 ∧ 15 ≤ p.1 ∧ p.1 ≤ 20) ∧
  (∀ r ∈ [15,16,17,18,19,20], ∃ w, possible w (r,9) ∧ both skips w = 4 ∧ both breaks w = 3)

def Retain : Prop :=
  (∀ p w, possible w p → Matches w.key Anchors.pins → 5 ≤ both skips w) ∧
  ∃ p w, possible w p ∧ Matches w.key Anchors.pins ∧ both skips w = 5 ∧ both breaks w = 2

end Zodiac.Only
