import Zodiac.Interior.Cover
import Zodiac.Interior.Restrictions

namespace Zodiac.Interior

open Clues

theorem coversAll : Covers (plans.map Plan.mask) := by
  constructor
  · intro m hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact (geometry p hp).1
  intro k ext free
  obtain ⟨p,hp,works⟩ := (four _).mp ⟨ext,free⟩
  exact ⟨p.mask,List.mem_map_of_mem hp,works⟩

theorem separate : ∀ a ∈ choices₁, ∀ b ∈ choices₂, ∀ x ∈ choices₃, ∀ y ∈ choices₄,
    [a,b,x,y].Nodup := by decide +kernel

theorem hit {k : Key Char} {menu choices : List Mask} (all : Covers menu)
    (allowed : Restrict k choices) : ∃ m ∈ menu, m ∈ choices := by
  obtain ⟨m,hm,ok⟩ := all.2 k allowed.1 allowed.2.1
  exact ⟨m,hm,allowed.2.2 m (all.1 hm) ok⟩

theorem minimal : Minimal := by
  refine ⟨coversAll,rfl,?_⟩
  intro menu all
  obtain ⟨a,ha,ca⟩ := hit all one
  obtain ⟨b,hb,cb⟩ := hit all two
  obtain ⟨x,hx,cx⟩ := hit all threeCases
  obtain ⟨y,hy,cy⟩ := hit all fourCases
  have sub : [a,b,x,y] ⊆ menu := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  exact (separate a ca b cb x cx y cy).length_le_of_subset sub

end Zodiac.Interior
