import Zodiac.Rotation.Statements

namespace Zodiac.Clues

open Rotation

def Units (k : Key Char) (a b : Word) : Prop :=
  ∃ start gap : Nat, start + a.length + gap + b.length ≤ z32.length ∧
    ((z32.map k).drop start).take a.length = a ∧
    ((z32.map k).drop (start + a.length + gap)).take b.length = b

def forward := [('A',"ADINS".toList), ('N',"ADINS".toList),
  ('M',"ADINSCHE".toList), ('0',"RADINSCHE".toList)]

def backward := [('A',"RADIHE".toList), ('N',"RADINS".toList),
  ('M',"RADINS".toList), ('0',"RADINSCHE".toList)]

def Forbidden (k : Key Char) (rules : List (Char × Word)) : Prop :=
  ∀ rule ∈ rules, k rule.1 ∉ rule.2

def UnitExclusions : Prop :=
  ∀ k : Key Char, Cycling k →
    (Units k "RADIANS".toList "INCHES".toList → Forbidden k forward) ∧
    (Units k "INCHES".toList "RADIANS".toList → Forbidden k backward)

end Zodiac.Clues
