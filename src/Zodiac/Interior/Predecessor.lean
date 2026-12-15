import Zodiac.Interior.Minimum
import Zodiac.Interior.Necessary

namespace Zodiac.Interior

open Rotation Alphabet

theorem reversed {cycle xs : Word} (h : Fragment cycle xs) :
    Fragment cycle.reverse xs.reverse := by
  obtain ⟨n,part⟩ := h
  refine ⟨n,?_⟩
  simpa [copies,List.reverse_flatten] using part.reverse

theorem reverseCommon {xs ys : Word} (h : Common xs ys) : Common xs.reverse ys.reverse := by
  obtain ⟨cycle,one,a,b⟩ := h
  exact ⟨cycle.reverse,(List.reverse_perm _).nodup_iff.mpr one,reversed a,reversed b⟩

theorem predecessor : Predecessor := by
  have conflict : ∀ i ∈ three, ∀ j ∈ z32.take 7,
      ('[',i) ∈ edges (retain [i,j,'['] z13).reverse ∧
      ('[',j) ∈ edges (retain [i,j,'['] z32).reverse ∧ i ≠ j := by
    decide +kernel
  intro k good i hi same j hj eq
  obtain ⟨a,b,ne⟩ := conflict i hi j hj
  have colors : ∀ u ∈ [i,j,'['], k u = k '[' := by simp [same,eq]
  obtain ⟨next,l,r⟩ := common_walk (reverseCommon (reduce good (k '[') _ colors))
  exact ne ((follows l _ a).symm.trans (follows r _ b))

end Zodiac.Interior
