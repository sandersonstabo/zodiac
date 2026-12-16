import Zodiac.Ends.Exchanged

namespace Zodiac.Ends

open Rotation

def consistent (x : Word) :=
  centered x ∧ parity x ['['] ∧ reduced x.eraseDups outgoing = outgoing ∧
    predict x.eraseDups outgoing = outgoing

def fourColumns (x : Word) := ∃ r ∈ List.range 13, 4 ≤ recovered x r

def origins :=
  ["AEKz0N0M0NA[M","AEKz0N0M0[NAM","AEKz0N0N0MA[M","AENz0K0M0NA[M",
   "AENz0K0M0[NAM","AENz0K0N0MA[M","AENz0N0K0MA[M"].map String.toList

def corrections (y : Word) (i j : Nat) :=
  (j = 10 ∧ i = 9 ∧ y ∈ ["AEKz0N0M0N[AM","AENz0K0M0N[AM"].map String.toList) ∨
  (j = 11 ∧ i = 10 ∧ y ∈ fiveTexts)

def PriorPatterns : Prop :=
  (∀ y, exactInput y → ∀ i j, i < j → j < 13 →
    (consistent (exchangeAt y i j) ↔ corrections y i j)) ∧
  (∀ x, (consistent x ∧ ∃ i ∈ List.range 13, ∃ j ∈ List.range 13, i < j ∧ exactInput (exchangeAt x i j))
    ↔ x ∈ origins) ∧
  origins.Nodup ∧ origins.length = 7 ∧
  (∀ x ∈ origins, follows x.eraseDups ↔ x ∈ origins.drop 3) ∧
  (∀ x ∈ origins, fourColumns x ↔ x = z13 ∨ x = "AEKz0N0M0[NAM".toList) ∧
  (∀ x ∈ origins, follows x.eraseDups ∧ fourColumns x ↔ x = z13)

end Zodiac.Ends
