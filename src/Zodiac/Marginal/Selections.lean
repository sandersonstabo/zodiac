import Zodiac.Marginal.Groups
import Zodiac.Marginal.Extension
import Zodiac.Counting.Core
import Zodiac.Profiles.Subset

namespace Zodiac.Marginal

open Rotation Counting Distance

theorem selectDraw {labels : Word} (nd : labels.Nodup) (source : Word) (w : Word) :
    Draw labels (injects labels source) w ↔ selection source labels.length w := by
  constructor
  · rintro ⟨j,h,rfl⟩
    refine ⟨?_,ndMap nd h.2,List.length_map j⟩
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact h.1 a ha
  · induction labels generalizing w with
    | nil =>
      intro h
      have z : w = [] := List.length_eq_zero_iff.mp h.2.2
      exact ⟨id,by simp [injects,z]⟩
    | cons a xs ih =>
      intro h
      obtain ⟨no,nx⟩ := List.nodup_cons.mp nd
      cases w with
      | nil => have e := h.2.2; contradiction
      | cons b ys =>
        obtain ⟨sub,good,len⟩ := h
        obtain ⟨fresh,ny⟩ := List.nodup_cons.mp good
        obtain ⟨j,hj,eq⟩ := ih nx ys ⟨fun _ h => sub (.tail _ h),ny,Nat.succ.inj len⟩
        let k := fun c => if c = a then b else j c
        have rest (x : Char) (hx : x ∈ xs) : k x = j x :=
          ite_eq_right (by rintro rfl; contradiction)
        have head : k a = b := ite_eq_left rfl
        have ne (x : Char) (hx : x ∈ xs) : k x ≠ b := by
          rw [rest x hx]
          exact fun h => fresh (eq ▸ List.mem_map.mpr ⟨_,hx,h⟩)
        refine ⟨k,⟨?_,?_⟩,by rw [List.map_cons,head,List.map_congr_left rest,eq]⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl|t
          · rw [head]; exact sub (.head _)
          rw [rest c t]
          exact hj.1 c t
        · intro c hc d hd same
          rcases List.mem_cons.mp hc with rfl|c1 <;> rcases List.mem_cons.mp hd with rfl|d1
          · rfl
          · exact False.elim (ne _ d1 (same.symm.trans head))
          · exact False.elim (ne _ c1 (same.trans head))
          · exact hj.2 c c1 d d1 ((rest c c1).symm.trans (same.trans (rest d d1)))

theorem selectionCount (labels source : Word) (h : labels.Nodup) (hs : source.Nodup) :
    Size (selection source labels.length) (falling source.length labels.length) :=
  (labelings labels source h hs).transport (selectDraw h source)

theorem decomposition : Decomposition := by
  intro v
  rw [injective,keyIff]
  have mem (x : Char) : x ∈ available (stencil v) ↔ x ∈ Partial.alphabet ∧ x ∉ stencil v := by
    simp [available]
  simp only [selection,subsetExpand,mem,missing,PairChoice.plain,List.nil_subset]
  simp only [stencil,subsetExpand,List.length_cons,List.length_nil,List.nodup_cons,List.nodup_nil,
    List.mem_cons,List.not_mem_nil,List.nil_subset]
  grind

end Zodiac.Marginal
