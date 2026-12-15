import Zodiac.Interior.Cycles

namespace Zodiac.Interior

open Rotation Clues Partial

def base (k : Key Char) : Mask := Rotation.old.map fun j => (j,k j)

theorem full (k : Key Char) (p : Plan) :
    signs (base k ++ p.mask) = Rotation.old ++ signs p.mask := by
  simp [base,signs,Function.comp_def]

theorem classes (k : Key Char) (p : Plan) (a : Char) :
    fiber (base k ++ p.mask) a = group k a ++ fiber p.mask a := by
  simp [fiber,signs,base,List.filter_map,group,project,Function.comp_def]
  apply List.filter_congr
  intro j _
  by_cases same : k j = a <;> simp [same]

theorem restricted {k : Key Char} (free : Free k) {a : Char} (ha : a ∈ labels) :
    group k a ∈ subsets single := by
  have eq : group k a = project k a single := by
    have s : single = Rotation.old.filter (fun i => !(repeated.contains i)) := by decide +kernel
    simp only [s,group,project,List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases b : i ∈ repeated
    · have ne : k i ≠ a := fun e => free i b (e.symm ▸ ha)
      simp [ne]
    simp [b]
  rw [eq]
  exact filter_in_subsets _ _

theorem compatible {k : Key Char} {p : Plan} (geo : Geometry p) (proof : Local p) (ext : Extendable k)
    (free : Free k) (ok : Ready k p) : Compatible (base k ++ p.mask) := by
  intro a
  rw [classes]
  by_cases ha : a ∈ labels
  · apply checked
    refine proof a ha _ (restricted free ha) ?_
    intro avoid j hj hthree
    exact ok j hthree ((mem_group.mp hj).2.symm ▸ avoid)
  have empty : fiber p.mask a = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    exact ha (geo.2.2.2.2.1 (value_iff.mpr ⟨i,fiber_iff.mp hi⟩))
  obtain ⟨s,t⟩ := Rotation.necessary ext
  rw [empty,List.append_nil,retain_short]
  exact common_old s t a

theorem assemble {k : Key Char} {p : Plan} (geo : Geometry p) (proof : Local p) (ext : Extendable k)
    (free : Free k) (ok : Ready k p) : CanUse k p.mask := by
  have unique := geo.2.2.1
  have small : (base k ++ p.mask).length ≤ 23 := by
    rw [List.length_append,base,List.length_map,geo.2.2.2.1]
    decide +kernel
  have covered : z13 ⊆ signs (base k ++ p.mask) := by
    rw [full]
    exact fun _ hi => List.mem_append_left _ (by simpa [Rotation.old] using hi)
  obtain ⟨other,valid,same,_⟩ := (criterion _ ((full k p).symm ▸ unique) covered small).mpr
    (compatible geo proof ext free ok)
  refine ⟨other,valid,?_,fun i hi => same i (List.mem_append_right _ hi)⟩
  intro j hj
  exact same (j,k j) (List.mem_append_left _ (List.mem_map.mpr
    ⟨j,by simpa [Rotation.old] using hj,rfl⟩))

theorem construct {k : Key Char} {p : Plan} (hp : p ∈ plans) (ext : Extendable k)
    (free : Free k) (ok : Ready k p) : CanUse k p.mask :=
  assemble (geometry _ hp) (certificate _ hp) ext free ok

end Zodiac.Interior
