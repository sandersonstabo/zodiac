import Zodiac.Multiplicity.Statements

namespace Zodiac.Covering

open Rotation Clues Multiplicity

abbrev Spot := Nat × Nat

def apart (p : Spot) : Bool := p.1 + 7 ≤ p.2 || p.2 + 6 ≤ p.1

def spots : List Spot :=
  (List.range 26).flatMap fun r =>
    ((List.range 27).map fun i => (r+1,i+1)).filter apart

def pins (p : Spot) : Mask :=
  ((z32.drop (p.1-1)).zip "RADIANS".toList) ++
  ((z32.drop (p.2-1)).zip "INCHES".toList)

def Works (k : Key Char) (p : Spot) :=
  ∃ j : Key Char, z13.map j = z13.map k ∧ Matches j (pins p) ∧
    Cycling j ∧ Upper j (z13 ++ z32)

def Covers (ps : List Spot) :=
  ps ⊆ spots ∧ ∀ k : Key Char, (∃ p ∈ spots, Works k p) → ∃ q ∈ ps, Works k q

def basis : List Spot :=
  [(10,17),(10,23),(10,24),(10,25),(10,26),(10,27),
   (12,19),(14,21),(15,7),(15,23),(15,24),(15,25),(15,26),(15,27),
   (17,11),(18,12),(21,3),(21,4),(22,8),(23,3),(23,4),(24,8)]

def Complete : Prop :=
  spots.length = 420 ∧ spots.Nodup ∧ basis.length = 22 ∧ Covers basis

def Minimal : Prop := ∀ ps, Covers ps → 22 ≤ ps.length

def units := "RADINSCHE".toList

def Avoids (k : Key Char) := ∀ c ∈ "AN0M".toList, k c ∉ units

def core : List Spot := [(12,19),(14,21),(17,11),(18,12)]

def Avoidance : Prop :=
  ∀ k : Key Char, Upper k (z13 ++ z32) → Cycling k →
    (Avoids k ↔ ∃ p ∈ core, Works k p)

def Shape : Prop :=
  ∀ p : Spot, p ∈ spots ↔
    1 ≤ p.1 ∧ p.1+6 ≤ z32.length ∧ 1 ≤ p.2 ∧ p.2+5 ≤ z32.length ∧
      (p.1+7 ≤ p.2 ∨ p.2+6 ≤ p.1)

end Zodiac.Covering
