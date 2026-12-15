import Zodiac.Lapses.Statements

namespace Zodiac.Lapses

def other := "BFGHJKMNOPQRUVWXYZ".toList
def untouched := 'D' :: 'L' :: other

def debit (l : Char) (xs : List Char) :=
  ((List.range (pool l).length).map fun i => lost (lane l 0 i) (xs.getD i ' ')).sum

def remaining (c : Schedule) :=
  debit 'D' (c 'D') + debit 'L' (c 'L') + (other.map fun l => debit l (c l)).sum

def complete (m : Mask) (c : Schedule) := cost m c + remaining c

def legal (c : Schedule) := ∀ l ∈ letters ++ untouched, valid c l

def FullMinimum : Prop :=
  (letters ++ untouched).Nodup ∧
  (letters ++ untouched).length = 26 ∧
  "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList.all (letters ++ untouched).contains = true ∧
  (∀ l ∈ untouched, ∀ m : Mask, ∀ i, lane l m i = lane l 0 i) ∧
  (∀ m c, legal c → 16 ≤ complete m c) ∧
  (∀ m, (∃ c, legal c ∧ complete m c = 16) ↔ eligible m = true)

end Zodiac.Lapses
