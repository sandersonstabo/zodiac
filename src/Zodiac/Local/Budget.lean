import Zodiac.Local.Statements

namespace Zodiac.Local

open Rotation Window Inverse
open Grammar (Expr Shape choices term fitting connects present)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad d : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {p q : Expr} {m : Shape} {s : String}

def widthList (d : Bool) := (menu d).map fun q => (term d q).length

def total (d : Bool) (s : String) :=
  ((menu d).map fun q => ((menu (!d)).map fun p =>
    (List.range (33 - (text d q s p).length)).length).sum).sum

def lengths (d : Bool) (n : Nat) :=
  ((widthList d).map fun u => ((widthList (!d)).map fun v => 33 - (u + n + v)).sum).sum

def Budget : Prop :=
  (menu true).length = 138 ∧ (menu false).length = 138 ∧
  (([false,true].map fun d => (joins.map (total d)).sum).sum = 75264)

theorem lengthsCount (d : Bool) (s : String) : total d s = lengths d s.length := by
  simp [total,lengths,widthList,Function.comp_def,text,headText,String.length_toList,Nat.add_assoc]

theorem budget : Budget := by
  unfold Budget joins
  simp only [List.map_cons,List.map_nil,lengthsCount]
  decide +kernel

end Zodiac.Local
