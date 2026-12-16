import Zodiac.Ends.Fill

namespace Zodiac.Ends

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

theorem completion : ∀ s ∈ pieces, parity (filled s) light →
    (filled s).eraseDups.drop 6 = "M[".toList → filled s = z13 := by
  unfold parity
  decide +kernel

theorem restoreInput {x : Word} (h : mask x) (t : test x) : x = z13 := by
  obtain ⟨rebuild,tail⟩ := fillEq h t
  have perm := h.1
  have even := h.2.1
  rw [←rebuild] at perm even tail
  exact rebuild.symm.trans (completion _ (pieceOrder rfl perm) even tail)

theorem shapeImplies {x : Word} (p : x.Perm z13) (h : countPattern x) :
    parity x singles ∧ centered x := by
  have len : x.length = 13 := p.length_eq
  have localCount (i : Nat) (hi : i ∈ List.range 13) :
      z13.count (x.getD i ' ') = z13.count (z13.getD i ' ') :=
    (p.count_eq _).symm.trans (h i hi)
  have triple (i : Nat) (hi : i ∈ List.range 13) (cnt : z13.count (z13.getD i ' ') = 3) :
      x.getD i ' ' = '0' := by
    have site : i < x.length := by rw [len]; exact List.mem_range.mp hi
    have known : x.getD i ' ' ∈ initial := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem site]
      exact List.mem_eraseDups.mpr (p.mem_iff.mp (List.getElem_mem site))
    exact (counts _ known).2.2 ((localCount i hi).trans cnt)
  constructor
  · intro i hi mem
    rw [len] at hi
    have single : ∀ c ∈ singles, z13.count c = 1 := by decide +kernel
    have slots : ∀ j ∈ List.range 13, z13.count (z13.getD j ' ') = 1 → j%2 = 1 := by decide +kernel
    exact slots _ hi ((localCount _ hi).symm.trans (single _ mem))
  · exact ⟨triple _ (by decide +kernel) (by decide +kernel),
      triple _ (by decide +kernel) (by decide +kernel),triple _ (by decide +kernel) (by decide +kernel)⟩

theorem rebuild : Rebuild := by
  have baseline : test z13 := ⟨by decide +kernel,by decide +kernel,6,by decide +kernel,by decide +kernel⟩
  have structureOf : countPattern z13 := fun _ _ => rfl
  have maskOf := shapeImplies (.refl _) structureOf
  have single (x : Word) (p : x.Perm z13) (e : parity x singles) (z : centered x)
      (k : test x) : x = z13 :=
    restoreInput ⟨p,paritySub e (by decide +kernel),z⟩ k
  refine ⟨fun x => ⟨fun h => restoreInput h.1 h.2,?_⟩,
    fun x => ⟨fun h => single x h.1 h.2.1 h.2.2.1 h.2.2.2,?_⟩,fun x => ⟨?_,?_⟩⟩
  · rintro rfl
    exact ⟨⟨.refl _,paritySub maskOf.1 (by decide +kernel),maskOf.2⟩,baseline⟩
  · rintro rfl
    exact ⟨.refl _,maskOf.1,maskOf.2,baseline⟩
  · rintro ⟨p,h,k⟩
    obtain ⟨e,z⟩ := shapeImplies p h
    exact single _ p e z k
  · rintro rfl
    exact ⟨.refl _,structureOf,baseline⟩

end Zodiac.Ends
