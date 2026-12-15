import Zodiac.Interior.Screen

namespace Zodiac.Interior

open Clues

def expandedPlans := plans ++ [c₁,d₁,h₁,h₂]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 512

theorem extendPlans : ∀ p ∈ expandedPlans, Geometry p ∧ Local p := by
  intro p hp
  rcases List.mem_append.mp hp with original | more
  · exact ⟨geometry p original,certificate p original⟩
  have extra : ∀ q ∈ [c₁,d₁,h₁,h₂], Geometry q ∧ Local q := by decide +kernel
  exact extra p more

theorem variants : ∀ row ∈ menus, row.length = 4 ∧ row ⊆ options ∧ rs.mask ∈ row ∧
    ∀ p ∈ plans, ∃ q ∈ expandedPlans, q.mask ∈ row ∧ q.avoid = p.avoid := by decide +kernel

theorem validMenu {menu row : List Mask} (listedRow : row ∈ menus) (pm : menu.Perm row) :
    Covers menu ∧ menu.length = 4 := by
  obtain ⟨len,inside,_,alt⟩ := variants _ listedRow
  refine ⟨⟨fun _ h => inside (pm.subset h),?_⟩,pm.length_eq.trans len⟩
  intro k ext free
  obtain ⟨p,hp,readyP⟩ := select k
  obtain ⟨q,hq,inRow,same⟩ := alt p hp
  have readyQ : Ready k q := by unfold Ready; rw [same]; exact readyP
  obtain ⟨geo,loc⟩ := extendPlans q hq
  exact ⟨q.mask,pm.symm.subset inRow,assemble geo loc ext free readyQ⟩

theorem unique : ∀ s ∈ menus, ∀ t ∈ menus, s ⊆ t → s = t := by decide +kernel

theorem classification : Classification := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · exact fun s hs t ht pm => unique s hs t ht pm.subset
  intro menu
  constructor
  · exact fun h => listed h.1 h.2
  rintro ⟨row,hm,pm⟩
  exact validMenu hm pm

theorem forced : Forced := by
  intro menu all len
  obtain ⟨row,h,pm⟩ := listed all len
  exact pm.symm.subset (variants row h).2.2.1

end Zodiac.Interior
