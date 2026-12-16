import Zodiac.Emission.Shift

namespace Zodiac.Emission

open Counting

theorem turn (m x : Nat) (h : x < 2*m) :
    x % m = if x < m then x else x - m := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem aSlot : ASlot := by
  intro m i j hi hj d hd
  unfold offset
  rw [turn _ _ (by omega),turn _ _ (by omega)]
  split <;> split <;> omega

theorem rotated (m a b i j d : Nat) (hi : i < m) (hj : j < m)
    (ha : a < m) (hb : b < m) (hd : d < m) (step : (i+d)%m = j) :
    (a+d)%m = b ↔ offset m i a = offset m j b := by
  rw [aSlot m a b ha hb d hd, (aSlot m i j hi hj d hd).mp step]
  unfold offset
  rw [turn m (m+j-i) (by omega),turn m (m+b-a) (by omega),
      turn m (m+a-i) (by omega),turn m (m+b-j) (by omega)]
  split <;> split <;> split <;> split <;> omega

theorem bySlot (m i j : Nat) (pairs : List (Nat × Nat)) (hi : i < m) (hj : j < m)
    (h : ∀ p ∈ pairs, p.1 < m ∧ p.2 < m) (d : Nat) :
    aligned m i j pairs d ↔ d = offset m i j ∧ equalGaps m i j pairs := by
  constructor
  · rintro ⟨hd,step,rest⟩
    refine ⟨(aSlot m i j hi hj d hd).mp step,fun p hp => ?_⟩
    exact (rotated m _ _ i j d hi hj (h p hp).1 (h p hp).2 hd step).mp (rest p hp)
  · rintro ⟨rfl,rest⟩
    have hd : offset m i j < m := Nat.mod_lt _ (by omega)
    have step := (aSlot m i j hi hj _ hd).mpr rfl
    refine ⟨hd,step,fun p hp => ?_⟩
    exact (rotated m _ _ i j _ hi hj (h p hp).1 (h p hp).2 hd step).mpr (rest p hp)

theorem phases : Phases := by
  intro m i j pairs hi hj h
  split
  · next hs =>
    apply (Size.single (offset m i j)).transport
    intro d
    rw [bySlot m i j pairs hi hj h, and_iff_left hs, eq_comm]
  · next hs =>
    exact Size.empty (fun d hd => hs ((bySlot m i j pairs hi hj h d).mp hd).2)

end Zodiac.Emission
