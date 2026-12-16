import Zodiac.Overlap.Restore

namespace Zodiac.Overlap

open Rotation

set_option maxRecDepth 24576
set_option maxHeartbeats 72000000

variable {α : Type} [DecidableEq α] {k f : Key α} {x y z : Word} {a : α} {b c : Char}

omit [DecidableEq α] in
theorem distinct (h : spare x y k f) (q : unique (retain y x) k) : unique x (extend y k f) := by
  intro s m t n e
  by_cases i : s ∈ y <;> by_cases j : t ∈ y <;> simp only [extend,i,j,↓reduceIte] at e
  · exact q s (by simp [retain,m,i]) t (by simp [retain,n,j]) e
  · exact False.elim (h.1 t n j s i e.symm)
  · exact False.elim (h.1 s m i t j e)
  exact h.2 s m i t n j e

theorem equivalence : Equivalence := by
  intro α inst k f x y p
  constructor
  · rintro ⟨_,h,g⟩
    exact necessary h g
  exact fun g => ⟨_,kept _ _ _,sufficient p g⟩

theorem injective : Injective := by
  intro α inst k f x y p
  constructor
  · rintro ⟨_,h,g,u⟩
    exact ⟨necessary h g,required h u⟩
  exact fun g => ⟨_,kept _ _ _,sufficient p g.1,distinct p g.2⟩

end Zodiac.Overlap
