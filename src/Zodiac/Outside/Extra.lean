import Zodiac.Outside.Closing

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

theorem checked (c : Char) (m : c ∈ "FS".toList) (j : Nat) (lt : j < 9) : freeOf c j = true := by
  change c ∈ ['F','S'] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases m with rfl|rfl <;> rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkF0
  · exact checkF1
  · exact checkF2
  · exact checkF3
  · exact checkF4
  · exact checkF5
  · exact checkF6
  · exact checkF7
  · exact checkF8
  · exact checkS0
  · exact checkS1
  · exact checkS2
  · exact checkS3
  · exact checkS4
  · exact checkS5
  · exact checkS6
  · exact checkS7
  · exact checkS8

theorem failed (m : c ∈ "FS".toList) : (edits (start 'L' c)).any (nearO (start 'L' c)) = false := by
  have spans : ∀ d ∈ "FS".toList, ∀ v ∈ edits (start 'L' d), ∃ j ∈ List.range 9, v ∈ tests d j := by
    decide +kernel
  apply List.any_eq_false.mpr
  intro v h
  obtain ⟨j,t,u⟩ := spans _ m _ h
  have a : (tests c j).any (nearO (start 'L' c)) = false := eq_of_beq (checked _ m _ (List.mem_range.mp t))
  exact List.any_eq_false.mp a _ u

theorem extra : Extra := by
  intro pad extend form ws x y h a e
  obtain ⟨n,_,_,s,_⟩ := shapes _ _ _ _ _ _ h
  have t := lastCopy h
  obtain ⟨width,z|⟨padFirst,z⟩⟩ := closing _ _ _ _ _ _ h e
  · rw [z] at t
    have p : Fills (start 'L' (atPos y 7)) (beginning y) := openMask h (.inr t.symm)
    have g := relaxedParse p n a
    rw [failed s] at g
    contradiction
  rw [z] at t
  exact ⟨padFirst,width,z,t⟩

end Zodiac.Outside
