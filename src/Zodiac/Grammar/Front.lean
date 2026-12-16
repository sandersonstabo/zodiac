import Zodiac.Grammar.Alignment

namespace Zodiac.Grammar

open Rotation Runs Counting Window Inverse Terms

set_option maxRecDepth 8192
set_option maxHeartbeats 44000000
set_option synthInstance.maxSize 2048

variable {k l : Key Char} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {m : Shape} {q : Expr} {o : Option String} {s : String} {d : Bool}

def fronts : List (Nat × Expr) := [
  (15,"ONE",false),(15,"A",false),(15,"ZERO",true),(15,"TWO",true),
  (15,"FOUR",true),(15,"FIVE",true),(15,"SIX",true),(15,"NINE",true),
  (15,"TEN",true),(15,"HALF",false),
  (16,"ONE",false),(16,"A",false),(16,"TWO",true),(16,"SIX",true),(16,"TEN",true),
  (17,"A",false),(18,"A",false)]

theorem frontCheck : ∀ q ∈ choices "A", ∀ i ∈ [15,16,17,18],
    i+q.1.length ≤ 19 → tests false (term false q) i → (i,q) ∈ fronts := by decide +kernel

theorem front (h : fitsWords pad extend m x y) : (m.1,m.2.1) ∈ fronts := by
  obtain ⟨_,hi,before,_⟩ := order h
  have n := (restricted h).1
  have size := names.1 _ h.2.1.1
  simp only [endB,second,measure,ite_true] at before
  apply frontCheck _ h.2.1.1 _ _ hi (lowerBand h.1 h.2.2.1)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

def candidates : List Shape :=
  (fronts.flatMap fun f => nh.map fun q => (f.1,f.2,11-q.1.length,q)).filter fun m =>
    decide (endB m ≤ m.1)

theorem narrowed (h : fitsWords pad extend m x y) : m ∈ candidates := by
  obtain ⟨n,ok⟩ := restricted h
  have bound := (order h).2.2.1
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,front h,List.mem_map.mpr ⟨_,ok,?_⟩⟩,decide_eq_true bound⟩
  have e : 11-m.2.2.2.1.length = m.2.2.1 := by omega
  rw [e]

end Zodiac.Grammar
