import Zodiac.Overlap.Readings
import Zodiac.Whole.Classification

namespace Zodiac.Overlap

open Rotation

set_option maxRecDepth 24576
set_option maxHeartbeats 72000000

variable {α : Type} [DecidableEq α] {k f : Key α} {x y z : Word} {a : α} {b c : Char}

def replacement : Key Char
  | 'N' => 'B'
  | '0' => 'J'
  | _ => 'K'

theorem unused : ∀ y ∈ Whole.rows.flatten, ∀ c ∈ "N0K".toList, replacement c ∉ y := by decide +kernel

theorem reduction : Reduction := by
  intro k x u q
  have e := Whole.spelled.mpr u
  rw [Whole.literalTable] at e
  have p : spare x z32 k replacement := by
    constructor
    · intro s m g t n b
      exact unused _ e s (q s m g) (b.symm ▸ List.mem_map_of_mem n)
    have j : unique "N0K".toList replacement := by
      unfold unique
      decide +kernel
    exact fun s m g t n h => j s (q s m g) t (q t n h)
  exact ⟨equivalence _ _ _ _ p,injective _ _ _ _ p⟩

end Zodiac.Overlap
