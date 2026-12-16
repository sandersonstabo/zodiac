import Zodiac.Ends.Historical

namespace Zodiac.Ends

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem inInitial {x : Word} {n : Nat} {c : Char} (h : c ∈ x.take n) :
    c ∈ x.eraseDups.take n := by
  have small : (x.take n).eraseDups.length ≤ n := by
    have le := (distinctFirst (x.take n)).length_le_of_subset
      (show (x.take n).eraseDups ⊆ x.take n from fun _ e => List.mem_eraseDups.mp e)
    exact Nat.le_trans le (List.length_take_le _ _)
  have eq := List.eraseDups_append (as := x.take n) (bs := x.drop n)
  rw [List.take_append_drop] at eq
  rw [eq]
  have part := List.take_sublist_take_left (l := (x.take n).eraseDups ++
    ((x.drop n).removeAll (x.take n)).eraseDups) small
  rw [List.take_left] at part
  exact part.subset (List.mem_eraseDups.mpr h)

theorem minimum : Minimum := by
  intro x p full f
  have candidates := (qualified _).mpr ⟨inputOrder p,f,beq_iff_eq.mpr full⟩
  have fact : ∀ s ∈ winners, 'z' ∉ s.take 3 := by decide +kernel
  have impossible : 'z' ∉ x.take 3 := fun h => (fact _ candidates) (inInitial h)
  have len : x.length = 13 := p.length_eq
  have atIndex (i : Nat) (hi : i < 3) : x.getD i ' ' ≠ 'z' := by
    intro eq
    have le : i < (x.take 3).length := by rw [List.length_take,len]; omega
    apply impossible
    exact List.mem_iff_getElem.mpr ⟨i,le,by rw [List.getElem_take]; exact getAt (by omega) eq⟩
  exact ⟨atIndex 0 (by decide),atIndex 1 (by decide),atIndex 2 (by decide)⟩

theorem hookSeparate {x : Word} (h : historical x) (t : test x) (f : follows x.eraseDups) :
    separate x := by
  intro r hr
  obtain ⟨perm,zeros,even⟩ := h
  have len : x.length = 13 := perm.length_eq
  have cnt : x.count 'z' = 1 := (perm.count_eq _).trans (by decide +kernel)
  obtain ⟨a,b,c⟩ := minimum _ perm t.2.1 f
  suffices h : visible x r ≠ 2 by
    have le : visible x r ≤ 2 := List.length_filter_le _ fixedSigns
    omega
  intro eq
  have all := List.length_filter_eq_length_iff.mp
    (show (fixedSigns.filter (sight x r)).length = fixedSigns.length from eq)
  have hook : x.getD ((4+r)%13) ' ' = '[' := eq_of_beq (all (7,'[') (by decide +kernel))
  have cross : x.getD ((23+r)%13) ' ' = 'z' := eq_of_beq (all (28,'z') (by decide +kernel))
  have left : (4+r)%13 < x.length := by rw [len]; omega
  have right : (23+r)%13 < x.length := by rw [len]; omega
  have p := even _ (List.mem_range.mpr left) (by rw [hook]; simp)
  have rel : ∀ j ∈ List.range 13, (4+j)%13%2 = 1 →
      (23+j)%13 = 0 ∨ (23+j)%13 = 2 ∨ (23+j)%13 = 4 ∨ (4+j)%13 < (23+j)%13 := by decide +kernel
  rcases rel _ hr p with i|i|i|i
  · rw [i] at cross
    contradiction
  · rw [i] at cross
    contradiction
  · rw [i,zeros.1] at cross
    contradiction
  · have z := (partialOrder t.1 ((4+r)%13+1)).2.2
    rw [List.take_succ_eq_append_getElem left,getAt left hook] at z
    have mem : 'z' ∈ x.take ((4+r)%13) := by simpa using z (by simp)
    exact earlierThan right cross cnt ((List.take_sublist_take_left (Nat.le_of_lt i)).subset mem)

end Zodiac.Ends
