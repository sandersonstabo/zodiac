import Zodiac.Outside.Check

namespace Zodiac.Outside

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (present lexicon first second)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

theorem forces (h : fits pad extend form ws x y) :
    form = none ∧ (x = Attestation.first ∨ x = Attestation.second) :=
  (Attestation.readings _ _ _ h.1 x).mp ⟨ws,h.2.1⟩

theorem count (h : simultaneous pad extend x y) (a : atPos y 0 = 'O')
    (p : Terms.position y (target none) 8) : (beginning y).count 'O' = 3 := by
  obtain ⟨_,g,_⟩ := (Inverse.decode ..).mp h
  have z := g.2.2.2.2.2.2.1 (0,25) (by decide +kernel)
  change (y.take 0).count (atPos y 0) + small pad (atPos y 0) = (y.take (8+17)).count (atPos y 0) at z
  have len : (y.drop 8).take 17 = target none := p.2
  have four : small pad 'O' = 4 := by cases pad <;> decide +kernel
  rw [a,List.take_zero,List.count_nil,Nat.zero_add,four,List.take_add,len,List.count_append] at z
  rw [show (target none).count 'O' = 1 by decide +kernel] at z
  unfold beginning
  omega

theorem copied (h : witness k extend x) :
    (ending (z32.map k)).take 5 = x.take 5 ∧
    (extend = true → atPos (ending (z32.map k)) 5 = atPos x 5) := by
  obtain ⟨a,n,o,g⟩ := Inverse.starts h
  rw [← h.2.2.2]
  change [k 'C',k 'E',k 'L',k 'z',k 'P'] = [k 'A',k 'E',k 'N',k 'z',k '0'] ∧ _
  rw [a,n,o]
  exact ⟨rfl,g⟩

theorem shapes : Shapes := by
  intro pad extend form ws x y h
  obtain ⟨rfl,f⟩ := forces h
  have sim := h.2.2.1
  obtain ⟨k,hw,rfl,hk⟩ := sim
  have p : Terms.position (z32.map k) (target none) 8 := h.2.2.2
  have w : atPos (z32.map k) 5 = 'C' := Terms.relative p (by rw [List.length_map]; rfl)
    (j:=5) (by decide +kernel)
  have e := copied hw
  have c : atPos (z32.map k) 0 = 'O' := calc
    _ = atPos x 0 := (Inverse.starts hw).1.trans (congrArg (fun r => atPos r 0) hw.2.2.2)
    _ = 'O' := by rcases f with rfl|rfl <;> rfl
  refine ⟨count ⟨k,hw,rfl,hk⟩ c p,c,w,?_,rfl,?_⟩
  · have t : atPos (z32.map k) 7 = atPos x 9 := congrArg (fun r => atPos r 9) hw.2.2.2
    rw [t]
    rcases f with rfl|rfl <;> decide +kernel
  rw [e.1]
  rcases f with rfl|rfl <;> rfl

end Zodiac.Outside
