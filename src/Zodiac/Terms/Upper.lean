import Zodiac.Terms.Band

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

instance (u v : Word) (r t : Nat) : Decidable (apart u v r t) := by
  unfold apart
  infer_instance

instance (extend : Bool) (u v : Word) (r t : Nat) : Decidable (allowedSwap extend u v r t) := by
  unfold allowedSwap
  infer_instance

theorem narrow (extend : Bool) : locations extend angle = [14,15,16,17,18,19] ∧
    locations extend distance = [3,11,14,15,16,17,18,19,20] := by
  cases extend <;> decide +kernel

theorem upper (s : simultaneous pad extend x y) (non : apart angle distance r t)
    (a : position y angle r) (b : position y distance t) : (r,t) ∈ nine := by
  have screen : ∀ i ∈ [14,15,16,17,18,19], ∀ j ∈ [3,11,14,15,16,17,18,19,20],
      apart angle distance i j → (i,j) ∈ nine := by decide +kernel
  have m := locate s a
  have n := locate s b
  rw [(narrow extend).1] at m
  rw [(narrow extend).2] at n
  exact screen _ m _ n non

def pass (extend : Bool) (u v : Word) :=
  ∀ r ∈ locations extend u, ∀ t ∈ locations extend v,
    r < t → apart u v r t → allowedSwap extend u v r t

instance (extend : Bool) (u v : Word) : Decidable (pass extend u v) := by unfold pass; infer_instance

theorem tested (extend : Bool) :
    (∀ v ∈ swaps distance, pass extend angle v) ∧
    (∀ u ∈ swaps angle, pass extend u distance) := by
  cases extend <;> decide +kernel

theorem swapUpper (h : changes u v) (lt : r < t) (p : place pad extend u v r t) :
    allowedSwap extend u v r t := by
  obtain ⟨non,x,y,s,a,b⟩ := p
  have ok : pass extend u v := by
    rcases h with ⟨rfl,h⟩|⟨h,rfl⟩
    · exact (tested _).1 _ h
    exact (tested _).2 _ h
  exact ok _ (locate s a) _ (locate s b) lt non

end Zodiac.Terms
