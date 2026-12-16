import Zodiac.Precedence.Room

namespace Zodiac.Precedence

open Numbers Counting

abbrev Layout := String × String × Nat × Nat

def placed (p q : Letters) (r i : Nat) :=
  apart r i p.length q.length ∧ ∃ k, spelled k r p ∧ spelled k i q

def admitted (back : Bool) (e : Layout) :=
  e.1 ∈ names ∧ e.2.1 ∈ names ∧
    placed (numeralUnit back e.1 "RADIANS") (numeralUnit back e.2.1 "INCHES") e.2.2.1 e.2.2.2

def Totals : Prop :=
  Size (admitted false) 30058 ∧ Size (admitted true) 29966

def cell (s : Nat) (p : Letters) (j : Nat) :=
  if j < s then none else p[j-s]?

def stamp (r i : Nat) (p q : Letters) (j : Nat) :=
  (cell r p j).or (cell i q j)

def agree (a b : Option Char) : Bool :=
  a.isNone || b.isNone || a == b

def passes (f : Nat → Option Char) : Bool :=
  agree (f 0) (f 25) && agree (f 1) (f 31) && agree (f 5) (f 13)

def Criterion : Prop :=
  ∀ r i p q, r + List.length p ≤ 32 → i + List.length q ≤ 32 → apart r i p.length q.length →
    (placed p q r i ↔ passes (stamp r i p q) = true)

def laterCount (p q : Letters) :=
  let slack := 33 - (p.length + q.length)
  ((List.range slack).map fun x =>
    ((List.range (slack-x)).filter fun t => passes (stamp x (x+p.length+t) p q)).length).sum

def rowCount (back : Bool) (a : String) :=
  let p := numeralUnit back a "RADIANS"
  (names.map fun b =>
    let q := numeralUnit back b "INCHES"
    laterCount p q + laterCount q p).sum

end Zodiac.Precedence
