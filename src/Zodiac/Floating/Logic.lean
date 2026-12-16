import Zodiac.Floating.Counts

namespace Zodiac.Floating

open Rotation Runs Window Inverse

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {joint : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem definite : gaps k a (amount joint k a) ↔ ¬ conflict joint k a := by
  have x := twentyFive (k:=k) (a:=a)
  have y := thirtyOne (k:=k) (a:=a)
  have z := eight (k:=k) (a:=a)
  have r : a ∈ outside.map k ↔ 0 < (outside.map k).count a := List.count_pos_iff.symm
  have t : a ∈ tailSigns.map k ↔ 0 < (tailSigns.map k).count a := List.count_pos_iff.symm
  have p : a ∈ (extra joint).map k ↔ 0 < ((extra joint).map k).count a := List.count_pos_iff.symm
  have d : a ∈ doubles.map k ↔ a = k 'C' ∨ a = k '9' ∨ a = k 'O' := by
    change a ∈ [k 'C',k '9',k 'O'] ↔ _
    simp
  have v : k 'C' ∈ outside.map k := List.mem_map_of_mem (by decide +kernel : 'C' ∈ outside)
  have u : k '9' ∈ outside.map k := List.mem_map_of_mem (by decide +kernel : '9' ∈ outside)
  rw [rangeOrder,conflict,d,r,t,p,amount,supply,List.map_append,List.count_append]
  by_cases e : a = k 'O'
  · rw [show [k 'O'].count a = 1 by rw [e,List.count_singleton_self]] at x y
    have n : a = k 'C' → 0 < (outside.map k).count a := fun h => r.mp (h.symm ▸ v)
    have m : a = k '9' → 0 < (outside.map k).count a := fun h => r.mp (h.symm ▸ u)
    grind
  rw [show [k 'O'].count a = 0 from List.count_eq_zero_of_not_mem (by simpa using e)] at x y
  grind

theorem criterion : Criterion := by
  intro j f s a
  rw [orderTest s,spacing,definite]

theorem bound : Bound := by
  constructor
  · intro f a h
    rw [criterion _ _ (by simp)]
    simp [extra,conflict] at h ⊢
    grind
  intro f s a h
  rw [criterion _ _ (fun _ => s)]
  change ¬ (_ ∨ _ ∨ (a ∈ [f 'C',f '9',f 'O'] ∧ _))
  simp at h ⊢
  grind

end Zodiac.Floating
