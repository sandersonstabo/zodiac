import Zodiac.Conjunction.Cycles

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

theorem criterion : Criterion := by
  intro pad extend form m x
  refine ⟨restriction m,?_⟩
  rintro ⟨k,h,rfl⟩
  obtain ⟨b,p,out⟩ := spare h.1.1
  obtain ⟨alpha,bound⟩ := budget m h p out
  obtain ⟨same,start,emit,read,_⟩ := emission k form extend b
  have simpleKey : simple (complete k form extend b) := simpleOf (by rw [same]; exact h.1.2.1)
  refine ⟨_,⟨_,⟨alpha,simpleKey,makesRun start,emit⟩,read,?_⟩,segment h.2 (finalSign k extend b)⟩
  apply (fitsBoth simpleKey pad).mpr
  rw [read]
  obtain ⟨a,d,_⟩ := qualityAssured pad form m
  exact ⟨cyclic m h p _ a,cyclic m h p _ d,bound⟩

end Zodiac.Conjunction
