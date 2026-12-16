import Zodiac.Terms.Upper

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

def passes (extend : Bool) (y : Word) (a : Char) :=
  copiesAgree y ∧ y ⊆ Partial.alphabet ∧ a ∈ Partial.alphabet ∧
  (signs.map (fromY y a)).Nodup ∧ atPos y 8 = atPos y 0 ∧ (extend = true → a = atPos y 30) ∧
  (∀ p ∈ [false,true], cycles (small p) y ∧ cycles (large p) y) ∧
  ∀ b ∈ (distinctSigns.map (fromY y a)).eraseDups,
     (distinctSigns.map (fromY y a)).count b ≤ sharedSize false b

instance (extend : Bool) (y : Word) (a : Char) : Decidable (passes extend y a) := by
  unfold passes copiesAgree cycles
  infer_instance

theorem raiseSize (pad : Bool) (b : Char) : sharedSize false b ≤ sharedSize pad b := by
  cases pad <;> simp [sharedSize,small,large,profile] <;> omega

theorem lift (h : passes extend y a) (pad old : Bool) (low : old = true → extend = true) :
    signature pad old y a := by
  obtain ⟨len,alpha,yes,nd,first,last,both,counts⟩ := h
  have c := both pad (by cases pad <;> simp)
  refine ⟨len,alpha,yes,nd,first,fun e => last (low e),c.1,c.2,?_⟩
  intro b
  by_cases mem : b ∈ distinctSigns.map (fromY y a)
  · exact Nat.le_trans (counts b (List.mem_eraseDups.mpr mem)) (raiseSize pad b)
  rw [List.count_eq_zero_of_not_mem mem]
  exact Nat.zero_le _

structure ProofRow where
  left : Nat
  right : Nat
  text : String
  letter : Char

def loc (z : ProofRow) := (z.left,z.right)

def good (extend : Bool) (u v : Word) (z : ProofRow) :=
  apart u v z.left z.right ∧ passes extend z.text.toList z.letter ∧
    position z.text.toList u z.left ∧ position z.text.toList v z.right

instance (extend : Bool) (u v : Word) (z : ProofRow) : Decidable (good extend u v z) := by
  unfold good position
  infer_instance

theorem attained {z : ProofRow} (h : good extend u v z) (pad old : Bool)
    (low : old = true → extend = true) : place pad old u v z.left z.right := by
  obtain ⟨non,yes,a,b⟩ := h
  exact ⟨non,_,_,(Inverse.decode ..).mpr ⟨_,lift yes pad old low,rfl⟩,a,b⟩

theorem present {list : List ProofRow} (ok : ∀ z ∈ list, good extend u v z)
    (pad old : Bool) (low : old = true → extend = true)
    (mem : (r,t) ∈ list.map loc) : place pad old u v r t := by
  obtain ⟨z,hz,e⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact attained (ok _ hz) pad old low

end Zodiac.Terms
