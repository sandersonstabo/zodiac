import Zodiac.Alternatives.Gain

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

variable {z : Word} {m : Shape}

theorem information (h : possible p extend x y) (bound : ∀ a, p a ≤ 7) :
    copiesAgree y ∧ atPos y 0 = atPos y 8 ∧ cycles p y := by
  obtain ⟨k,w,rfl,f⟩ := h
  exact ⟨markOrder k,(starts w).1,((fitsIff w.2.1 bound).mp f).1⟩

theorem eachSide (h : twoReadings extend x y z) :
    (copiesAgree y ∧ atPos y 0 = atPos y 8 ∧ cycles early y) ∧
    (copiesAgree z ∧ atPos z 0 = atPos z 8 ∧ cycles late z) :=
  ⟨information h.1 (monotone (pad := false)).1.2,information h.2 (monotone (pad := false)).2.1.2⟩

theorem fixedForty (mem : m ∈ further) (h : has y m) (cy : copiesAgree y) :
    atPos y 0 = 'D' ∧ atPos y 5 = 'Y' := by
  have endpoints : atPos y 25 = 'D' ∧ atPos y 13 = 'Y' := by
    simp only [further,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;>
      exact ⟨(relative (j:=5) h.1 cy.1 (by decide +kernel)).trans (by decide +kernel),
        (relative (j:=4) h.2 cy.1 (by decide +kernel)).trans (by decide +kernel)⟩
  exact ⟨(cy.2 (0,25) (by decide +kernel)).trans endpoints.1,
    (cy.2 (5,13) (by decide +kernel)).trans endpoints.2⟩

theorem doubleNeed (mem : m ∈ further) : ¬ drift extend m := by
  rintro ⟨_,x,y,z,j,both,p,_,one⟩
  obtain ⟨⟨cy,_,f⟩,⟨cz,_,g⟩⟩ := eachSide both
  obtain ⟨a,b⟩ := fixedForty mem p cy
  have diff := increase _ _ _ _ _ cy cz f g one
  have d := diff (0,25) (by decide +kernel)
  have v := diff (5,13) (by decide +kernel)
  simp only [oneMore,a,b] at d v
  have h := (d (by decide +kernel)).2.2.2
  have k := (v (by decide +kernel)).2.2.2
  exact (by decide +kernel : 'D' ≠ 'Y') (h.symm.trans k)

end Zodiac.Alternatives
