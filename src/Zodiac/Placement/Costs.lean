import Zodiac.Placement.Statements
import Zodiac.Clues.Masks

namespace Zodiac.Placement

open Rotation Clues

def Minimum (w : String) (a b : Word) (n : Nat) : Prop :=
  (∀ k : Key Char, Cycling k → z13.map k = w.toList →
    ∀ m ∈ placements a b, n ≤ mismatches k m) ∧
  ∃ k : Key Char, Cycling k ∧ z13.map k = w.toList ∧
    ∃ m ∈ placements a b, mismatches k m = n

def Costs (w : String) (f r : Nat) : Prop :=
  Minimum w "RADIANS".toList "INCHES".toList f ∧
  Minimum w "INCHES".toList "RADIANS".toList r

def leaders : List (String × Nat × Nat) :=
  [("SOUGHTHEHOUSE",4,3),("SOUTHTHEHOUSE",4,3),("SMUCHTHEHOUSE",4,4),
   ("CHIEFOFAFRICA",5,5),("INTHEDESERTIS",5,5),
   ("HECHURUBUNCHB",2,2),("PUMPHTHCHAMPC",2,2),("BECOMEMYMACBY",1,1),
   ("HECOMEMYMYCHY",2,2),("AACABABUBECAU",3,3),("PAMPHTHCHAMPC",2,2),
   ("PERIODOROURPR",0,1),("BILITYTOTELBO",0,0),("YELLONOTONLYT",0,0)]

def Leaders := ∀ row ∈ leaders, Costs row.1 row.2.1 row.2.2

end Zodiac.Placement
