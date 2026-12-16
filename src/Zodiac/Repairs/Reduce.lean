import Zodiac.Repairs.Statements
import Zodiac.Interior.Cover

namespace Zodiac.Repairs

open Rotation Clues Interior Partial

def reduce (k : Key Char) (p : Plan) : Plan :=
  ⟨p.mask.filter fun q => !(repeated.map k).contains q.2, p.avoid⟩

theorem remaining {k : Key Char} {a : Char} (ha : a ∉ repeated.map k) :
    group k a ∈ subsets single := by
  have eq : group k a = project k a single := by
    have s : single = Rotation.old.filter (fun i => !(repeated.contains i)) := by decide +kernel
    simp only [s,group,project,List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases b : i ∈ repeated
    · have ne : k i ≠ a := fun e => ha (List.mem_map.mpr ⟨i,b,e⟩)
      simp [ne]
    simp [b]
  rw [eq]
  exact filter_in_subsets _ _

theorem sameFiber (k : Key Char) (p : Plan) (a : Char) :
    fiber (reduce k p).mask a = if a ∈ repeated.map k then [] else fiber p.mask a := by
  simp only [reduce,fiber,signs,List.filter_filter]
  split
  next h =>
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro q _
    by_cases e : q.2 = a <;> simp [e,h]
  next h =>
    congr 1
    apply List.filter_congr
    intro q _
    by_cases e : q.2 = a <;> simp [e,h]

theorem reducedCompatible {k : Key Char} {p : Plan} (hp : p ∈ plans)
    (ext : Extendable k) (ok : Ready k p) : Compatible (base k ++ (reduce k p).mask) := by
  intro a
  rw [classes,sameFiber]
  have fallback : Common (retain (group k a ++ []) z13) (retain (group k a ++ []) z32) := by
    obtain ⟨s,t⟩ := Rotation.necessary ext
    rw [List.append_nil,retain_short]
    exact common_old s t a
  split
  next => exact fallback
  next h =>
    by_cases ha : a ∈ labels
    · apply checked
      refine certificate p hp a ha _ (remaining h) ?_
      intro avoid j hj hthree
      exact ok j hthree ((mem_group.mp hj).2.symm ▸ avoid)
    have empty : fiber p.mask a = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      exact ha ((geometry p hp).2.2.2.2.1 (value_iff.mpr ⟨i,fiber_iff.mp hi⟩))
    rw [empty]
    exact fallback

end Zodiac.Repairs
