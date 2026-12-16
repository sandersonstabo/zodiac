import Zodiac.Grammar.Statements

namespace Zodiac.Grammar

open Rotation Runs Counting Window Inverse Terms

set_option maxRecDepth 8192
set_option maxHeartbeats 44000000
set_option synthInstance.maxSize 2048

variable {k l : Key Char} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {m : Shape} {q : Expr} {o : Option String} {s : String} {d : Bool}

theorem core (h : Terms.position y (u ++ v ++ w) i) :
    Terms.position y v (i+u.length) := by
  have n := h.1
  simp only [List.length_append] at n
  refine ⟨by omega,?_⟩
  rw [← List.drop_drop]
  have eq := congrArg (fun z : Word => (z.drop u.length).take v.length) h.2
  simp only [List.length_append,List.drop_take,List.take_take] at eq
  rw [Nat.min_eq_left (by omega)] at eq
  simpa [List.append_assoc] using eq

theorem measure (d : Bool) (q : Expr) :
    (term d q).length = q.1.length + (if d then 4 else 6) +
      if q.2 then (if d then 2 else 1) else 0 := by
  cases d <;> rcases q with ⟨s,_|_⟩ <;> simp [term,String.length_toList]

theorem names : (∀ q ∈ choices "A", 1 ≤ q.1.length) ∧
    (∀ q ∈ choices "AN", 2 ≤ q.1.length) := by decide +kernel

theorem bands (extend : Bool) :
    locations extend "RADIAN".toList = [14,15,16,17,18,19] ∧
    locations extend "INCH".toList = [3,9,11,14,15,16,17,18,19,20,21] := by
  cases extend <;> decide +kernel

theorem order (h : fitsWords pad extend m x y) :
    14 ≤ m.1 + m.2.1.1.length ∧ m.1 + m.2.1.1.length ≤ 19 ∧ endB m ≤ m.1 ∧
    m.2.2.1 + m.2.2.2.1.length ∈ [3,9,11,14] := by
  have u := locate h.1 (core h.2.2.1)
  have v := locate h.1 (core h.2.2.2)
  simp only [Bool.false_eq_true,ite_false,ite_true,String.length_toList] at u v
  rw [(bands extend).1] at u
  rw [(bands extend).2] at v
  have e := names.1 _ h.2.1.1
  have f := names.2 _ h.2.1.2.1
  have non := h.2.1.2.2
  simp only [Terms.apart,first,second,measure,Bool.false_eq_true,ite_true,ite_false] at non
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u v
  simp only [endB,second,measure,ite_true,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem lowerBand (s : simultaneous pad extend x y) (h : Terms.position y u i) :
    tests false u i := by
  have b := (of_decide_eq_true (List.mem_filter.mp (locate s h)).2).2
  have sub : ∀ c ∈ z32, band extend c ⊆ band false c := by cases extend <;> decide +kernel
  intro j hj
  have bound := List.mem_range.mp hj
  have hi : i+j < z32.length := by
    change i+j < 32
    have length := h.1
    omega
  have mem : atPos z32 (i+j) ∈ z32 := by
    rw [Inverse.atIndex hi]
    exact List.getElem_mem hi
  exact sub _ mem (b j hj)

end Zodiac.Grammar
