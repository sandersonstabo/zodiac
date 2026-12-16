import Zodiac.Transfer.Tests

namespace Zodiac.Transfer

open Rotation Overlap
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}

theorem limit (e : Near w v) (m : p ∈ slots) (t : agrees p v) :
    31 ≤ w.length ∧ w.length ≤ 33 ∧ coarse w w.length = true := by
  obtain ⟨i,h⟩ := Whole.alignment e
  obtain ⟨l,o,r,_⟩ := t
  have b := (bounded _ m).1
  rcases h with h|h|h|h
  · have n := h.1
    have f : w.length = 31 := by omega
    have a := h.2 5
    have c := h.2 13
    have q := h.2 p.1
    have s := h.2 31
    refine ⟨by omega,by omega,?_⟩
    simp [coarse,f,nine,Whole.pair]
    grind
  · have n := h.1
    have f : w.length = 33 := by omega
    have a := h.2 5
    have c := h.2 13
    refine ⟨by omega,by omega,?_⟩
    simp [coarse,f,Whole.pair]
    grind
  · have n := h.1
    have f : w.length = 32 := by omega
    have a := h.2 5
    have c := h.2 13
    have q := h.2 p.1
    have s := h.2 31
    refine ⟨by omega,by omega,?_⟩
    simp [coarse,f,nine,Whole.pair]
    grind
  · have n := h.1
    have f : w.length = 32 := by omega
    have a := h.2 5
    have c := h.2 13
    have q := h.2 p.1
    have s := h.2 31
    refine ⟨by omega,by omega,?_⟩
    simp [coarse,f,nine,Whole.pair]
    grind

def AllTested : Prop := ∀ d : Bool, ((menu d).all (batch d)) = true

theorem verified (a : AllTested) (q : Whole.phrase w) (e : Near w v) (m : p ∈ slots) (t : agrees p v) :
    solved w = true := by
  obtain ⟨l,n,c⟩ := limit e m t
  obtain ⟨d,o,h,f,j,r,y,rfl⟩ := q
  have s := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (a d) _ h) _ j) _ y
  unfold text at *
  rw [List.length_append] at l n c
  simpa only [test,l,n,decide_true,c,Bool.true_and,Bool.not_true,Bool.false_or] using s

end Zodiac.Transfer
