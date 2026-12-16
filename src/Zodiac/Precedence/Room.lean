import Zodiac.Precedence.Exclusion
import Zodiac.Pruning.Feasible

namespace Zodiac.Precedence

open Numbers Pruning Rotation Turns

def piece (s n : Nat) := (z32.drop s).take n

def known (r i n m : Nat) := z13 ++ piece r n ++ piece i m

def numeralUnit (back : Bool) (a u : String) :=
  (if back then a.toList.reverse else a.toList) ++ u.toList

def units (back : Bool) (a b : String) :=
  numeralUnit back a "RADIANS" ++ numeralUnit back b "INCHES"

def Enough : Prop :=
  ∀ back, ∀ a ∈ names, ∀ b ∈ names, ∀ r i, ∀ w : Schedule,
    let p := numeralUnit back a "RADIANS"
    let q := numeralUnit back b "INCHES"
    let s := known r i p.length q.length
    spelled w.key r p → spelled w.key i q → apart r i p.length q.length →
    Assigned w s → Completes w s

def small (c d : Char) :=
  "AENz0KM[".toList.filter fun j => j != c && j != d

theorem leftover : ∀ c ∈ ['E','['], ∀ d ∈ ['A','M','z'],
    (small c d).length = 6 ∧ ∀ j ∈ z13, j ∈ small c d ∨ j = c ∨ j = d := by decide +kernel

theorem readPiece {s n j : Nat} {c : Char}
    (atCell : z32[j]? = some c) (yes : covers s n j) : c ∈ piece s n := by
  unfold covers at yes
  have h : (piece s n)[j-s]? = some c := by
    rw [piece,List.getElem?_take_of_lt (by omega),List.getElem?_drop,
      show s+(j-s)=j by omega,atCell]
  exact List.mem_iff_getElem?.mpr ⟨_,h⟩

theorem readText {k : Key Char} {p : Letters} {s : Nat} (h : spelled k s p) :
    (piece s p.length).map k = p := by
  apply List.ext_getElem?
  intro j
  rw [piece,List.map_take,List.map_drop,List.getElem?_take,List.getElem?_drop]
  by_cases lt : j < p.length
  · rw [ite_eq_left lt]
    exact (h.2 _ _ (List.getElem?_eq_getElem lt)).trans (List.getElem?_eq_getElem lt).symm
  rw [ite_eq_right lt,List.getElem?_eq_none (by omega)]

set_option maxRecDepth 8192
set_option maxHeartbeats 92000000

theorem supply : ∀ back : Bool, ∀ a ∈ names, ∀ b ∈ names,
    (units back a b).eraseDups.length ≤ 16 := by decide +kernel

end Zodiac.Precedence
