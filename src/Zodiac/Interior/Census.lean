import Zodiac.Interior.Number
import Zodiac.Interior.Alphabet

namespace Zodiac.Interior

open Rotation Capacities Counting

theorem image (w : Word) :
    (∃ x, Admits true (.excluding labels) x ∧ x.map letter = w) ↔ Reading w := by
  constructor
  · rintro ⟨x,⟨k,ext,free,rfl⟩,rfl⟩
    refine ⟨?_,letter ∘ k,(List.map_map ..).symm,?_⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact uppercase i
    apply (four _).mp
    exact ⟨(expanded k).mpr ext,(excluded k).mp free⟩
  rintro ⟨upper,k,rfl,p,hp,other,valid,same,ok⟩
  let f := index ∘ k
  have agree : ∀ j ∈ z13, (letter ∘ f) j = k j :=
    fun j hj => encode _ (upper _ (List.mem_map_of_mem hj))
  have pair := (four (letter ∘ f)).mpr
    ⟨p,hp,other,valid,fun j hj => (same j hj).trans (agree j hj).symm,ok⟩
  refine ⟨z13.map f,⟨f,(expanded f).mp pair.1,(excluded f).mpr pair.2,rfl⟩,?_⟩
  rw [List.map_map]
  exact List.map_congr_left agree

theorem census : Census := by
  have same : ∀ x : List Letter, (x.map letter).map index = x := by
    intro x
    simp [List.map_map,Function.comp_def,decode]
  have inj : ∀ x y : List Letter, x.map letter = y.map letter → x = y := by
    intro x y h
    simpa only [same] using congrArg (List.map index) h
  exact (number.image (List.map letter) (fun x _ y _ => inj x y)).transport image

end Zodiac.Interior
