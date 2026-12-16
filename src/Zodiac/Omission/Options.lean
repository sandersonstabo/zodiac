import Zodiac.Omission.Table

namespace Zodiac.Omission

open Rotation Runs Counting Window Inverse Terms Projection Amend
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 38000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

theorem restrictWidth (s : simultaneous pad extend x y) (h : position y w t) :
    t ∈ locations false w := by
  have inside := h.1
  obtain ⟨_,marks⟩ := of_decide_eq_true (List.mem_filter.mp (locate s h)).2
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨inside,?_⟩⟩
  intro j hj
  have sub : ∀ c ∈ z32, band extend c ⊆ band false c := by cases extend <;> decide +kernel
  have len : t+j < z32.length := by
    have := List.mem_range.mp hj
    change t+j < 32
    omega
  exact sub _ (by rw [Inverse.atIndex len];exact List.getElem_mem len) (marks _ hj)

theorem sharedLetter (s : simultaneous pad extend (z13.map k) y) (p : position y v t)
    (seen : a ∈ signs.map k) (step : a = 'C' ∨ a = 'H') (hi : i < v.length)
    (eq : atPos v i = a) : atPos z32 (t+i) ∈ z13 := by
  obtain ⟨l,w,rfl,_,g⟩ := s
  have mem : a ∈ z13.map l := by
    rw [w.2.2.2]
    exact List.map_subset k (by decide +kernel) seen
  obtain ⟨c,hc,read⟩ := List.mem_map.mp mem
  have one : sole l a := by rcases step with rfl|rfl;exact loneC g;exact loneH g
  rw [shared p hi eq one read hc]
  exact hc

theorem indexC (h : v.idxOf 'C' < v.length) : atPos v (v.idxOf 'C') = 'C' := by
  rw [Inverse.atIndex h,List.getElem_idxOf]

theorem options (s : simultaneous pad extend (z13.map k) y) (a : position y angle r)
    (p : position y v t) (non : Terms.apart angle v r t) (seen : 'C' ∈ signs.map k)
    (kind : more distance v) : rangeCase v r t ∨ (∃ b, v = distance.insertIdx 2 b ∧ t = 6) := by
  have loc := locate s a
  rw [(narrow extend).1] at loc
  have basic (m : v ∈ rearranged) : rangeCase v r t :=
    smallTable _ m _ (restrictWidth s p)
      (fun h => sharedLetter s p seen (.inl rfl) h (indexC h)) _ loc non
  rcases kind with swap|⟨i,h,rfl⟩|⟨i,h,b,_,rfl⟩
  · exact .inl (basic (List.mem_append.mpr (.inl swap)))
  · exact .inl (basic (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩))))
  right
  obtain ⟨ne,range⟩ := longTable i (List.mem_range.mpr (by omega))
  rw [fillSlot h] at p non
  have link : attached (slot i) t := by
    intro hj
    exact sharedLetter s p seen (.inl rfl) (by simpa using hj) ((unchanged _ hj (Ne.symm ne)).trans (indexC hj))
  unfold Terms.apart at non
  rw [List.length_set] at non
  obtain ⟨rfl,rfl⟩ := range _ (wild s p) link _ loc non
  exact ⟨b,rfl,rfl⟩

end Zodiac.Omission
