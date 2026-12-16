import Zodiac.Omission.Statements

namespace Zodiac.Omission

open Rotation Runs Counting Window Inverse Terms Projection Amend
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 38000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def rearranged :=
  swaps distance ++ (List.range distance.length).map distance.eraseIdx

def exchanged : Word := "INCEHS".toList

def attached (w : Word) (t : Nat) :=
  w.idxOf 'C' < w.length → atPos z32 (t+w.idxOf 'C') ∈ z13

instance (w : Word) (t : Nat) : Decidable (attached w t) := by
  unfold attached
  infer_instance

def rangeCase (v : Word) (r t : Nat) :=
  (v = lessC ∧ (t = 9 ∨ t = 14 ∧ r = 19 ∨ t = 21 ∨ t = 26)) ∨
  (v = lessH ∧ t = 26) ∨ (v = exchanged ∧ t = 26)

instance (v : Word) (r t : Nat) : Decidable (rangeCase v r t) := by
  unfold rangeCase
  infer_instance

theorem smallTable : ∀ w ∈ rearranged, ∀ t ∈ locations false w, attached w t →
    ∀ r ∈ [14,15,16,17,18,19], Terms.apart angle w r t → rangeCase w r t := by
  decide +kernel

def slot (i : Nat) := distance.insertIdx i 'A'

theorem longTable : ∀ i ∈ List.range (distance.length+1), (slot i).idxOf 'C' ≠ i ∧
    ∀ t ∈ compatible (slot i) i, attached (slot i) t →
      ∀ r ∈ [14,15,16,17,18,19], Terms.apart angle (slot i) r t → i = 2 ∧ t = 6 := by
  decide +kernel

theorem fillSlot (hi : i ≤ distance.length) (b : Char) :
    distance.insertIdx i b = (slot i).set i b := by
  have range : i ∈ [0,1,2,3,4,5,6] := List.mem_range.mpr (Nat.lt_succ_iff.mpr hi)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at range
  rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Zodiac.Omission
