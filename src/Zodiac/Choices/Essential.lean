import Zodiac.Choices.Census
import Zodiac.Choices.Escape

namespace Zodiac.Choices

open Covering

set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

theorem witness : ∀ p ∈ mandatory, ∃ t ∈ examples, t.1 = p := by decide +kernel

theorem exclusive : ∀ q ∈ spots, ∀ t ∈ supported q, t.1 ∈ mandatory → q = t.1 :=
  by decide +kernel

theorem otherChoices : ∀ g ∈ groups, ∀ p ∈ g,
    p ∉ mandatory → p ≠ (14,21) → ∃ q ∈ g, q ≠ p := by decide +kernel

theorem removable : Covers (spots.erase (14,21)) := by
  refine ⟨List.erase_subset,?_⟩
  intro k any
  obtain ⟨p,hp,ok⟩ := complete.2.2.2.2 k any
  by_cases eq : p = (14,21)
  · subst p
    obtain ⟨q,hq,v⟩ := replaceOne ok
    have possible : extra ⊆ spots.erase (14,21) := by decide +kernel
    exact ⟨q,possible hq,v⟩
  exact ⟨p,(List.mem_erase_of_ne eq).mpr (complete.2.2.2.1 hp),ok⟩

theorem essential : Essential := by
  intro p hp
  constructor
  · intro always
    have noteq : p ≠ (14,21) := by
      rintro rfl
      have h := always _ removable
      exact ((complete.2.1.mem_erase_iff.mp h).1 rfl).elim
    apply Classical.byContradiction
    intro absent
    have hit : Hits groups (spots.erase p) := by
      intro g hg
      have pick : ∃ q ∈ g, q ≠ p := by
        by_cases mem : p ∈ g
        · exact otherChoices g hg p mem absent noteq
        have nonempty : ∀ row ∈ groups, ∃ q ∈ row, True := by decide +kernel
        obtain ⟨q,hq,_⟩ := nonempty g hg
        exact ⟨q,hq,fun eq => mem (eq ▸ hq)⟩
      obtain ⟨q,hq,ne⟩ := pick
      have ok := distinct.2.2 (List.mem_flatten.mpr ⟨_,hg,hq⟩)
      exact ⟨q,hq,(List.mem_erase_of_ne ne).mpr ok⟩
    have h := always _ (sufficesFor List.erase_subset hit)
    exact (complete.2.1.mem_erase_iff.mp h).1 rfl
  intro needed ps h
  obtain ⟨t,ht,eq⟩ := witness _ needed
  obtain ⟨mem,yes⟩ := certified (List.all_eq_true.mp separate.2.2 _ ht)
  obtain ⟨q,hq,valid⟩ := h.2 _ ⟨_,mem,yes⟩
  have same := exclusive _ (h.1 hq) t (recorded ht valid) (eq.symm ▸ needed)
  exact (same.trans eq) ▸ hq

end Zodiac.Choices
