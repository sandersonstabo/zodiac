import Zodiac.Swap.Totals

namespace Zodiac.Swap

open Rotation Orders Counting Panel

theorem preserved (w : Word) : into .held w ↔ Draw z13 together w := by
  constructor
  · rintro ⟨r,hr,k,h,rfl⟩
    exact ⟨k,(both k).mpr ⟨r,hr,h⟩,rfl⟩
  rintro ⟨k,h,rfl⟩
  obtain ⟨r,hr,good⟩ := (both k).mp h
  exact ⟨r,hr,k,good,rfl⟩

theorem lostHere (w : Word) :
    into .lost w ↔ Draw z13 (fun k => Eligible k ∧ collision k) w := by
  constructor
  · rintro ⟨r,hr,k,⟨⟨good,fit⟩,bad⟩,rfl⟩
    exact ⟨k,⟨(filtering k).mpr ⟨good,r,hr,fit⟩,bad⟩,rfl⟩
  rintro ⟨k,⟨ok,bad⟩,rfl⟩
  obtain ⟨good,r,hr,fit⟩ := (filtering k).mp ok
  exact ⟨r,hr,k,⟨⟨good,fit⟩,bad⟩,rfl⟩

theorem retained : Retained := by
  intro s hs
  have size := (allParts .held).transport preserved
  rw [keptCount] at size
  exact ((fixed _ _ hs _ _).mpr size).transport (jointText hs)

theorem units : Units := by
  intro s hs
  have count : Size (Changed s Eligible) 54960558 :=
    ((fixed _ _ hs _ _).mpr Panel.count).diff (retained s hs) (fun _ h => h.1)
    |>.transport (by intro w; unfold Changed; grind)
  have lost : Size (fun w => Changed s Eligible w ∧ Lost s w) 34604384 := by
    have size := (allParts .lost).transport lostHere
    rw [lostCount] at size
    apply ((fixed _ _ hs _ _).mpr size).transport
    intro w
    constructor
    · rintro ⟨k,⟨ok,bad⟩,rfl⟩
      have drop := (joint hs ok).mpr bad
      refine ⟨⟨⟨k,ok,rfl⟩,?_⟩,drop⟩
      rintro ⟨j,hj,eq⟩
      exact drop.2 ⟨j,Orders.subset hj,eq⟩
    rintro ⟨⟨⟨k,h,rfl⟩,_⟩,loss⟩
    exact ⟨k,⟨h,(joint hs h).mp loss⟩,rfl⟩
  refine ⟨count,lost,?_⟩
  apply (count.diff lost (fun _ h => h.1)).transport
  intro w
  grind

end Zodiac.Swap
