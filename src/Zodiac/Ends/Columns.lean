import Zodiac.Ends.History

namespace Zodiac.Ends

open Rotation

def exactChain (x : Word) :=
  x.Perm z13 ∧ project x.eraseDups before = incoming ∧ predict x.eraseDups outgoing = outgoing

def lines (x : Word) (r : Nat) :=
  x.Perm z13 ∧ r ∈ List.range 13 ∧ recovered x r = 5 ∧ reduced x.eraseDups outgoing = outgoing ∧
    predict x.eraseDups outgoing = outgoing

def Connection : Prop :=
  (∀ x, exactChain x → ∀ r ∈ List.range 13, ¬(sight x r (9,'M') ∧ sight x r (26,'E'))) ∧
  (∀ x, exactChain x → ∀ r ∈ List.range 13, recovered x r ≤ 4) ∧
  (∃ x, exactChain x ∧ reduced x.eraseDups outgoing = outgoing ∧ ∃ r ∈ List.range 13, recovered x r = 4)

def fiveTexts := ["AEKz0N0M0N[AM","AEKz0N0N0M[AM","AENz0K0M0N[AM","AENz0K0N0M[AM","AENz0N0K0M[AM"].map String.toList
def nearTexts := fiveTexts.drop 2

def Five : Prop :=
  (∀ x r, lines x r → r = 6 ∧ firstLast x ∧ x.getD 3 ' ' = 'z' ∧ x.getD 10 ' ' = '[' ∧
    project x.eraseDups before ≠ incoming) ∧
  (∀ x, centered x ∧ (∃ r, lines x r) ↔ x ∈ fiveTexts) ∧
  (∀ x, centered x ∧ (∃ r, lines x r) ∧ follows x.eraseDups ↔ x ∈ nearTexts)

end Zodiac.Ends
