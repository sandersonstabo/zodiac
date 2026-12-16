import Zodiac.Inverse.Inventory

namespace Zodiac.Inverse

open Rotation Runs Counting Window

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {a : Char} {i j n : Nat}

theorem firstPositions :
    ∀ i ∈ List.range z32.length,
      z32.idxOf (atPos z32 i) = i ∨ (z32.idxOf (atPos z32 i),i) ∈ pairs := by decide +kernel

theorem original (h : copiesAgree y) (a : Char) : z32.map (fromY y a) = y := by
  have size : z32.length = y.length := h.1.symm
  apply List.ext_getElem (by rw [List.length_map,size])
  intro i hi hj
  have hz : i < z32.length := by omega
  have mem := List.getElem_mem hz
  have no : ∀ c ∈ z32, c ≠ 'N' ∧ c ≠ '0' ∧ c ≠ 'K' := by decide +kernel
  obtain ⟨n,c,q⟩ := no _ mem
  rw [List.getElem_map,← atIndex hj]
  simp only [fromY,n,c,q,ite_false]
  have atI := firstPositions i (List.mem_range.mpr hz)
  rw [atIndex hz] at atI
  rcases atI with r|r
  · rw [r]
  exact h.2 _ r

theorem spelled (y : Word) (a : Char) :
    z13.map (fromY y a) = inferred y a := by rfl

theorem starts (h : witness k extend x) : holdsStart extend k := by
  obtain ⟨_,_,⟨_,_,r⟩,_⟩ := h
  refine ⟨(r 0 (by cases extend <;> decide)).symm,(r 2 (by cases extend <;> decide)).symm,
    (r 4 (by cases extend <;> decide)).symm,?_⟩
  intro e
  exact (r 5 (by rw [e]; decide)).symm

theorem coincide (h : witness k extend x) (s : Char) (hs : s ∈ z13 ++ z32) :
    fromY (z32.map k) (k 'K') s = k s := by
  have sub : z13 ++ z32 ⊆ "N0K".toList ++ z32 := by decide +kernel
  rcases List.mem_append.mp (sub hs) with old|same
  · change s ∈ ['N','0','K'] at old
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old
    rcases old with rfl|rfl|rfl
    · exact (starts h).2.1
    · exact (starts h).2.2.1
    rfl
  exact List.map_inj_left.mp (original (markOrder k) (k 'K')) s same

theorem asAlphabet (h : copiesAgree y) (alpha : y ⊆ Partial.alphabet) (yes : a ∈ Partial.alphabet) :
    alphabetic (fromY y a) := by
  intro c hc
  have sub : z13 ++ z32 ⊆ "N0K".toList ++ z32 := by decide +kernel
  have covers (s : Char) (hs : s ∈ z32) : fromY y a s ∈ Partial.alphabet := by
    apply alpha
    have m := List.mem_map_of_mem (f := fromY y a) hs
    rwa [original h a] at m
  rcases List.mem_append.mp (sub hc) with old|same
  · change c ∈ ['N','0','K'] at old
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old
    rcases old with rfl|rfl|rfl
    · exact covers 'L' (by decide +kernel)
    · exact covers 'P' (by decide +kernel)
    exact yes
  exact covers _ same

theorem keys (h : witness k extend x) (l : Word) (sub : l ⊆ z13 ++ z32) :
    l.map (fromY (z32.map k) (k 'K')) = l.map k :=
  List.map_congr_left fun c hc => coincide h c (sub hc)

theorem reconstruct (h : witness k extend x) : x = inferred (z32.map k) (k 'K') := by
  rw [← spelled,keys h z13 (by decide +kernel)]
  exact h.2.2.2.symm

end Zodiac.Inverse
