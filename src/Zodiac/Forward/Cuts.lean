import Zodiac.Forward.Divide

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

theorem firstSize (hq : q ∈ choices "A") : 7 ≤ (front q).length := by
  have n := Grammar.names.1 q hq
  rw [front,Grammar.measure]
  simp only [Bool.false_eq_true,ite_false]
  omega

theorem lastSize (hd : d ∈ joins) (hp : p ∈ choices "AN") : 9 ≤ (tail d p).length := by
  have l := Grammar.names.2 p hp
  have m : 3 ≤ d.length := (show ∀ s ∈ joins, 3 ≤ s.length by decide +kernel) d hd
  rw [tail,List.length_append,String.length_toList,Grammar.measure]
  simp only [ite_true]
  omega

theorem firstEnd (s : simultaneous pad extend x y) (h : Terms.position y (front q) i) :
    20 ≤ i+(front q).length := by
  have pos := Grammar.core h
  rw [String.length_toList] at pos
  have st := locate s pos
  simp only [Bool.false_eq_true,ite_false,(Grammar.bands extend).1] at st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at st
  rw [front,Grammar.measure]
  simp only [Bool.false_eq_true,ite_false]
  omega

theorem lastStart (s : simultaneous pad extend x y) (h : Terms.position y (tail d p) i)
    (hd : d ∈ joins) (hp : p ∈ choices "AN") : i ≤ 16 := by
  have pos := Grammar.core (splitPos h).2
  rw [String.length_toList,String.length_toList] at pos
  have st := locate s pos
  simp only [ite_true,(Grammar.bands extend).2] at st
  have bx : i + d.length + p.1.length ≤ 21 := by
    exact (show ∀ j ∈ [3,9,11,14,15,16,17,18,19,20,21], j ≤ 21 by decide +kernel) _ st
  have l := Grammar.names.2 p hp
  have m : 3 ≤ d.length := (show ∀ s ∈ joins, 3 ≤ s.length by decide +kernel) d hd
  omega

def leftEnd := [7,9,10,12,14,15,16]
def rightCut := [20,21,22,23,24]

def shortTail : List (String × Expr) :=
  [("AND","ONE",false),("AND","AN",false),("AND","TWO",true),("AND","SIX",true),
   ("AND","TEN",true),("AND","HALF",false),("PLUS","ONE",false),("PLUS","AN",false)]

def lastChoice (j : Nat) (d : String) (p : Expr) :=
  j ∈ leftEnd ∧ (j = 14 → (d,p) ∈ shortTail) ∧ (j = 16 → (d,p) = ("AND","AN",false))

instance (j : Nat) (d : String) (p : Expr) : Decidable (lastChoice j d p) := by
  unfold lastChoice
  infer_instance

theorem checkTail :
    ∀ p ∈ choices "AN", ∀ d ∈ joins, ∀ j ∈ [6,7,8,9,10,11,12,13,14,15,16],
      j+(tail d p).length ≤ 32 → tests false (tail d p) j → lastChoice j d p := by decide +kernel

theorem rightExact (s : simultaneous pad extend x y) (h : Terms.position y (tail d p) j)
    (hs : 6 ≤ j) (hd : d ∈ joins) (hp : p ∈ choices "AN") : lastChoice j d p := by
  have bound := lastStart s h hd hp
  apply checkTail p hp d hd j _ h.1 (Grammar.lowerBand s h)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

end Zodiac.Forward
