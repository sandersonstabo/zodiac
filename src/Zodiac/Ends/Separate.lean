import Zodiac.Ends.Shape

namespace Zodiac.Ends

open Rotation

theorem paritySub {x a b : Word} (h : parity x a) (sub : b ⊆ a) : parity x b :=
  fun i hi mem => h i hi (sub mem)

theorem separated : SeparateMarks := by
  intro x perm order even r hr
  have len : x.length = 13 := perm.length_eq
  have cnt : x.count 'z' = 1 := (perm.count_eq _).trans (by decide +kernel)
  suffices h : visible x r ≠ 2 by
    have le : visible x r ≤ 2 := List.length_filter_le _ fixedSigns
    omega
  intro eq
  have all := List.length_filter_eq_length_iff.mp
    (show (fixedSigns.filter (sight x r)).length = fixedSigns.length from eq)
  have hook : x.getD ((4+r)%13) ' ' = '[' := eq_of_beq (all (7,'[') (by decide +kernel))
  have cross : x.getD ((23+r)%13) ' ' = 'z' := eq_of_beq (all (28,'z') (by decide +kernel))
  have a : (4+r)%13 < x.length := by rw [len]; omega
  have b : (23+r)%13 < x.length := by rw [len]; omega
  have p := even _ (List.mem_range.mpr a) (by rw [hook]; simp)
  have q := even _ (List.mem_range.mpr b) (by rw [cross]; simp)
  have rel : ∀ j ∈ List.range 13, (4+j)%13%2 = 1 → (23+j)%13%2 = 1 →
      (4+j)%13 < (23+j)%13 := by decide +kernel
  have earlier := rel _ hr p q
  have z := (partialOrder order ((4+r)%13+1)).2.2
  rw [List.take_succ_eq_append_getElem a,getAt a hook] at z
  have mem : 'z' ∈ x.take ((4+r)%13) := by simpa using z (by simp)
  exact earlierThan b cross cnt ((List.take_sublist_take_left (Nat.le_of_lt earlier)).subset mem)

end Zodiac.Ends
