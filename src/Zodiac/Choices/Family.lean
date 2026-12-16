import Zodiac.Choices.Companions

namespace Zodiac.Choices

open Covering

def alternativesFor (p : Spot) (g : List Spot) :=
  ∀ q ∈ g, Given (pins q) ∧ (q = p ∨ transfer (pins p) (pins q) = true)

instance (p : Spot) (g : List Spot) : Decidable (alternativesFor p g) := by
  unfold alternativesFor
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

theorem matched :
    ∀ g ∈ groups, ∃ t ∈ examples, ∀ s ∈ groups, t.1 ∈ s → s = g := by decide +kernel

theorem replacements :
    ∀ p ∈ basis, ∃ g ∈ groups, p ∈ g ∧ alternativesFor p g := by decide +kernel

theorem distinct : groups.flatten.Nodup ∧ groups.length = 22 ∧ groups.flatten ⊆ spots :=
  by decide +kernel

theorem forced {ps : List Spot} (h : Covers ps) (size : ps.length = 22) :
    Hits groups ps := by
  intro g hg
  obtain ⟨t,ht,identity⟩ := matched g hg
  obtain ⟨mem,yes⟩ := certified (List.all_eq_true.mp separate.2.2 _ ht)
  obtain ⟨p,hp,ok⟩ := h.2 _ ⟨_,mem,yes⟩
  have okAt := (limits p (h.1 hp)).2 (every h size hp) _ (recorded ht ok)
  simp only [allowed,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem] at okAt
  obtain ⟨s,hs,there,part⟩ := okAt
  exact ⟨p,identity _ hs part ▸ there,hp⟩

theorem sufficesFor {ps : List Spot} (sub : ps ⊆ spots) (hit : Hits groups ps) : Covers ps := by
  refine ⟨sub,?_⟩
  intro k works
  obtain ⟨p,hp,ok⟩ := complete.2.2.2.2 k works
  obtain ⟨g,hg,_,good⟩ := replacements p hp
  obtain ⟨q,hq,chosen⟩ := hit g hg
  obtain ⟨given,eq|moves⟩ := good q hq
  · exact ⟨q,chosen,eq.symm ▸ ok⟩
  obtain ⟨sound,support,_⟩ := ready ok
  exact ⟨q,chosen,extend given sound (preservation support moves)⟩

theorem family : Family := by
  intro ps sub size
  exact ⟨fun h => forced h size,sufficesFor sub⟩

end Zodiac.Choices
