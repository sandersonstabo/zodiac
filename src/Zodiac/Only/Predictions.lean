import Zodiac.Only.Statements

namespace Zodiac.Only

open Covering Clues Rotation Turns

def whereIs (w : Schedule) (a : Char) :=
  (List.range 32).filterMap fun i => if w.key (z32.getD i ' ') = a then some (i+1) else none

def holds (w : Schedule) (p : Spot) := possible w p ∧ both skips w ≤ 4

def Letters : Prop :=
  ∀ w p, holds w p → whereIs w 'O' = [] ∧ whereIs w 'M' = [] ∧
    whereIs w 'I' = [9,p.1+3] ∧ whereIs w 'N' = [10,p.1+5,29]

def Tight : Prop :=
  ∀ w p, holds w p →
    (wheel w 'I').length = 2 ∧ (wheel w 'N').length = 3 ∧
    (wheel w 'M').length = 1 ∧ (wheel w 'O').length = 1 ∧
    skips w 'I' z13 = 1 ∧ skips w 'N' z13 = 2 ∧ skips w 'S' z32 = 1 ∧
    both breaks w = 3

end Zodiac.Only
