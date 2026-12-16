import Zodiac.Conjunction.Recovered

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

open Projection (selections cardinal selectedLength)

theorem totals : Totals := by
  intro pad extend form m
  have n := cardinal (staircase pad extend _ m) (by simp)
  change Size _ (Projection.draws 0 _) at n
  rw [count pad extend _ m] at n
  have full : ∀ v, selections [] (sets pad extend form) v → v.length = 8 :=
    fun _ h => (selectedLength h.2).trans (length ..)
  apply (n.image (readOff form) (fun u h v g => unique form (full _ h) (full _ g))).transport
  intro x
  rw [criterion _ _ _ m x]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨k,rfl⟩ := recover (full _ h) form
    exact ⟨k,completeMenu m h,(readKey form k).symm⟩
  rintro ⟨k,h,rfl⟩
  exact ⟨_,constrained h m,readKey form k⟩

end Zodiac.Conjunction
