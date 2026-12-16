import Zodiac.Projection.Force

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char}

def blocked (x : Word) :=
  'H' ∈ x ∨ 'C' ∈ x ∨ atPos x 2 = 'D'

instance (x : Word) : Decidable (blocked x) := by unfold blocked; infer_instance

theorem shut (h : blocked x) : ¬ admits pad extend true x := by
  intro yes
  obtain ⟨k,w,rfl⟩ := (criterion ..).mp yes
  have sub : z13.map k ⊆ signs.map k := List.map_subset k (by decide +kernel)
  rcases h with seen|seen|d
  · exact w.2.2.2.1 (sub seen)
  · exact w.2.2.1 (sub seen)
  apply w.2.2.2.2 rfl
  change k 'N' = 'D' at d
  rw [← d]
  cases extend <;> exact .tail _ (.head _)

def exampleAt (side : Bool) (i : Nat) (b : Char) (z : ProofRow) :=
  i < (unitAt side).length ∧ b ∈ Partial.alphabet ∧ b ≠ atPos (unitAt side) i ∧
    good true (if side then angle.set i b else angle)
      (if side then distance else distance.set i b) z ∧ blocked (inferred z.text.toList z.letter)

instance (side : Bool) (i : Nat) (b : Char) (z : ProofRow) : Decidable (exampleAt side i b z) := by
  unfold exampleAt
  infer_instance

theorem enters (pad extend : Bool) {z : ProofRow} (h : exampleAt side i b z) :
    adds pad extend side i := by
  obtain ⟨hi,mem,ne,⟨non,p,left,right⟩,conflict⟩ := h
  exact ⟨hi,_,b,mem,ne,⟨_,_,_,(Inverse.decode ..).mpr ⟨_,lift p pad extend (fun _ => rfl),rfl⟩,
    left,right,non⟩,shut conflict⟩

theorem fourSites : FourSites := by
  intro pad extend side i
  refine ⟨onlyFour,?_⟩
  cases side
  · change i = 1 ∨ i = 2 ∨ i = 3 → _
    rintro (rfl|rfl|rfl)
    · exact enters pad extend (by decide +kernel :
        exampleAt false 1 'L' ⟨14,7,"LGLOOMOILCHESMRADIANSONEELBADENG",'N'⟩)
    · exact enters pad extend (by decide +kernel :
        exampleAt false 2 'L' ⟨14,6,"LCLOOGINLHESOGRADIANSONNELBADEIC",'I'⟩)
    exact enters pad extend (by decide +kernel :
      exampleAt false 3 'A' ⟨14,26,"LSLSSGODLBOOOGRADIANSNHEELINCAES",'E'⟩)
  change i = 2 → _
  rintro rfl
  exact enters pad extend (by decide +kernel :
    exampleAt true 2 'A' ⟨14,3,"SGSINCHESFOOOCRAAIANSOLNNSADBILG",'L'⟩)

end Zodiac.Projection
