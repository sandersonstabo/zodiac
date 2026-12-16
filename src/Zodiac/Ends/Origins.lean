import Zodiac.Ends.Inverse

namespace Zodiac.Ends

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 1024

theorem correctSource (y : Word) (e : exactInput y) (i j : Nat) (lt : i < j) (bound : j < 13) :
    consistent (exchangeAt y i j) ↔ corrections y i j := by
  have finite : ∀ t ∈ fiveTexts, ∀ a ∈ List.range 13, ∀ b ∈ List.range 13, a < b →
      (consistent (exchangeAt t a b) ↔ corrections t a b) := by
    unfold consistent centered parity corrections
    decide +kernel
  have h (p : y ∈ fiveTexts) := finite y p i (List.mem_range.mpr (Nat.lt_trans lt bound))
    j (List.mem_range.mpr bound) lt
  constructor
  · intro a
    exact (h ((fiveExact.2.1 y).mp ⟨restoreCenter e lt bound a,e⟩)).mp a
  · intro a
    have small : ∀ t ∈ ["AEKz0N0M0N[AM","AENz0K0M0N[AM"].map String.toList, t ∈ fiveTexts := by
      decide +kernel
    exact (h (a.elim (fun v => small y v.2.2) (fun v => v.2.2))).mpr a

theorem getOrigin (x : Word) :
    (consistent x ∧ ∃ i ∈ List.range 13, ∃ j ∈ List.range 13, i < j ∧ exactInput (exchangeAt x i j))
    ↔ x ∈ origins := by
  constructor
  · rintro ⟨ok,i,_,j,hj,lt,eq⟩
    have bound := List.mem_range.mp hj
    have h := eq
    obtain ⟨_,u⟩ := h
    have len : (exchangeAt x i j).length = 13 := u.1.length_eq
    have m : j < x.length := by rw [lengthAt] at len; omega
    have good : consistent (exchangeAt (exchangeAt x i j) i j) := by rwa [involution lt m]
    have member := (fiveExact.2.1 _).mp ⟨restoreCenter eq lt bound good,eq⟩
    have table : ∀ y ∈ fiveTexts, ∀ a ∈ List.range 13, ∀ b ∈ List.range 13,
        corrections y a b → exchangeAt y a b ∈ origins := by
      unfold corrections
      decide +kernel
    have back := table _ member i (List.mem_range.mpr (Nat.lt_trans lt bound)) j hj
      ((correctSource _ eq i j lt bound).mp good)
    rwa [involution lt m] at back
  · intro h
    have table : ∀ y ∈ origins, consistent y ∧ ∃ i ∈ List.range 13, ∃ j ∈ List.range 13,
        i < j ∧ exchangeAt y i j ∈ fiveTexts := by
      unfold consistent centered parity
      decide +kernel
    obtain ⟨ok,i,hi,j,hj,lt,t⟩ := table x h
    exact ⟨ok,i,hi,j,hj,lt,((fiveExact.2.1 _).mpr t).2⟩

theorem priorPatterns : PriorPatterns := by
  refine ⟨correctSource,getOrigin,by decide +kernel,by decide +kernel,?_,?_,?_⟩
  · unfold follows
    decide +kernel
  · unfold fourColumns
    decide +kernel
  · unfold fourColumns follows
    decide +kernel

end Zodiac.Ends
