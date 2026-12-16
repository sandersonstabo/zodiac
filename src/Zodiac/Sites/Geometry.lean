import Zodiac.Sites.Statements
import Zodiac.Covering.Transfer

namespace Zodiac.Sites

open Rotation Clues Catalog Covering Partial

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem widths : ∀ op ∈ [Edit.replace,.omit], ∀ i ∈ List.range 13,
    ((pair op i).1.length,(pair op i).2.length) =
      (if op = .replace then (7,6) else if i < 7 then (6,6) else (7,5)) := by decide +kernel

theorem shape (x y : Nat) (p : Spot) :
    p ∈ positions x y ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + x ≤ z32.length + 1 ∧
    p.2 + y ≤ z32.length + 1 ∧ (p.1 + x ≤ p.2 ∨ p.2 + y ≤ p.1) := by
  rcases p with ⟨r,i⟩
  simp [positions]
  constructor
  · rintro ⟨a,ha,b,⟨hb,h⟩,rfl,rfl⟩
    omega
  rintro ⟨hr,hi,xs,ys,apart⟩
  exact ⟨r-1,by omega,i-1,⟨by omega,by omega⟩,by omega,by omega⟩

theorem unique (x y : Nat) : (positions x y).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range.filter _).imp
    intro i j lt
    simp
    omega
  apply List.pairwise_lt_range.imp
  intro i j lt a ha b hb
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
  simp
  omega

theorem full : Full := by
  intro op site hsite
  have eq := widths op (by cases op <;> simp) site (List.mem_range.mpr hsite)
  have small : (positions 7 6).length = 420 := by decide +kernel
  have left : (positions 6 6).length = 462 := by decide +kernel
  have right : (positions 7 5).length = 462 := by decide +kernel
  refine ⟨?_,unique _ _,fun p => shape _ _ p⟩
  unfold places
  by_cases h : op = .replace
  · simp [h] at eq ⊢
    rwa [eq.1,eq.2]
  by_cases hs : site < 7 <;> simp [h,hs] at eq ⊢ <;> rwa [eq.1,eq.2]

theorem bounded (op : Edit) (site : Nat) (p : Spot) : signs (demands op site p) ⊆ glyphs := by
  intro i hi
  obtain ⟨a,h⟩ := sign_iff.mp hi
  apply domain.2.2.2.2.2.1
  rcases List.mem_append.mp (List.mem_filter.mp h).1 with l|r
  · exact List.mem_of_mem_drop (List.of_mem_zip l).1
  exact List.mem_of_mem_drop (List.of_mem_zip r).1

end Zodiac.Sites
