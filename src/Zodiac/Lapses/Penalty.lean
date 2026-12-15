import Zodiac.Lapses.Complete

namespace Zodiac.Lapses

def moves (m : Mask) := (List.range 8).countP (chosen m)

def charge (p d : Nat) (m : Mask) (c : Schedule) :=
  p * moves m + d * complete m c

def Best (p d : Nat) (m : Mask) : Prop :=
  ∃ c, legal c ∧ ∀ n s, legal s → charge p d m c ≤ charge p d n s

def Range (p d : Nat) (m : Mask) : Prop :=
  (m = 43 ∧ 2*p ≤ 13*d) ∨
  (m = 34 ∧ 13*d ≤ 2*p ∧ p ≤ 7*d) ∨
  (m = 2 ∧ 7*d ≤ p ∧ p ≤ 14*d) ∨
  (m = 0 ∧ 14*d ≤ p)

def Tradeoff : Prop :=
  ∀ (p d : Nat), 0 < p → 0 < d → ∀ m : Mask, Best p d m ↔ Range p d m

def UnitPenalty : Prop :=
  (∀ m, Best 1 1 m ↔ m = 43) ∧ (∃ c, legal c ∧ charge 1 1 43 c = 20) ∧
  ((sites.zipIdx.filter (fun v => chosen 43 v.2)).map (fun v => v.1.1) = [98,108,147,233])

end Zodiac.Lapses
