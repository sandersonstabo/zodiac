import Zodiac.Grammar.Band

namespace Zodiac.Grammar

open Rotation Runs Counting Window Inverse Terms

set_option maxRecDepth 8192
set_option maxHeartbeats 44000000
set_option synthInstance.maxSize 2048

variable {k l : Key Char} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {m : Shape} {q : Expr} {o : Option String} {s : String} {d : Bool}

def nh : List Expr :=
  [("ONE",false),("AN",false),("FOUR",true),("SIX",true),("SIXTYONE",true),("SIXTYSIX",true)]

def possibleEnd (q : Expr) (t : Nat) :=
  q.1.length ≤ t ∧ t - q.1.length + (term true q).length ≤ 18 ∧
  tests false (term true q) (t-q.1.length)

instance (q : Expr) (t : Nat) : Decidable (possibleEnd q t) := by
  unfold possibleEnd
  infer_instance

theorem endCheck : ∀ q ∈ choices "AN", ∀ t ∈ [3,9,11,14],
    possibleEnd q t → t = 11 ∧ q ∈ nh := by decide +kernel

theorem restricted (h : fitsWords pad extend m x y) :
    m.2.2.1 + m.2.2.2.1.length = 11 ∧ m.2.2.2 ∈ nh := by
  obtain ⟨_,hi,before,positions⟩ := order h
  have size := names.1 _ h.2.1.1
  change m.2.2.1 + (term true m.2.2.2).length ≤ m.1 at before
  apply endCheck _ h.2.1.2.1 _ positions
  unfold possibleEnd
  rw [Nat.add_sub_cancel]
  exact ⟨by omega,by omega,lowerBand h.1 h.2.2.2⟩

theorem alignment : Alignment := by
  intro pad ext m x y h
  have n := (restricted h).1
  have ix : Terms.position y "INCH".toList 11 := by
    have g := core h.2.2.2
    rw [String.length_toList,n] at g
    exact g
  refine ⟨n,(order h).2.2.1,ix,?_⟩
  obtain ⟨k,_,rfl,_⟩ := h.1
  have cy := markOrder k
  exact (cy.2 (5,13) (by decide +kernel)).trans
    ((relative (j:=2) ix cy.1 (by decide +kernel)).trans (by decide +kernel))

end Zodiac.Grammar
