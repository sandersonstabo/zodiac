import Zodiac.Conjunction.Pins

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

theorem spareTest (pad : Bool) :
    ∀ f ∈ menu pad,
      (∀ a ∈ useBoth pad, 1+(fee f).count a ≤ sharedSize pad a → a ∈ common pad f) ∧
      (∀ a ∈ multiple, 2+(fee f).count a ≤ sharedSize pad a → a ∈ doubles f) := by
  cases pad <;> decide +kernel

theorem sufficientFunds (m : form ∈ menu pad) (hw : witness k extend x)
    (h : position (z32.map k) (target form) (begins form))
    (one : fits k (small pad)) (two : fits k (large pad)) :
    shape pad extend form (signs.map k) := by
  have key := needed hw hw one two
  obtain ⟨single,double⟩ := spareTest pad form m
  refine ⟨key.1,key.2.1,?_,?_⟩
  · intro a ha
    have rb := price hw h one two a
    have lg := List.count_pos_iff.mpr ha
    exact single a (key.2.2.1 ha) (by omega)
  intro a ha
  have rb := price hw h one two a
  have l := List.count_pos_iff.mpr (List.take_subset _ _ ha)
  have r := List.count_pos_iff.mpr ha
  exact double a (key.2.2.2 ha) (by omega)

theorem restriction (m : form ∈ menu pad) (h : short pad extend form x) :
    allowed pad extend form x := by
  obtain ⟨_,⟨k,hw,rfl,one,two⟩,s⟩ := h
  exact ⟨k,⟨sufficientFunds m hw s one two,forced m hw s⟩,hw.2.2.2⟩

theorem separation : Separation := by
  intro pad extend x a m left right
  obtain ⟨k,⟨_,_,kn⟩,e⟩ := restriction (show none ∈ menu pad from .head _) left
  obtain ⟨l,⟨_,_,lr,_⟩,f⟩ := restriction m right
  have g := congrArg (fun t : Word => atPos t 7) (e.trans f.symm)
  change k 'M' = l 'M' at g
  exact (show 'N' ≠ 'R' by decide +kernel) (kn.symm.trans (g.trans lr))

end Zodiac.Conjunction
