import Zodiac.Connected.Separation
import Zodiac.Whole.Classification

namespace Zodiac.Connected

open Rotation Runs Window Inverse
open Forward (Near)
open Whole (phrase reading)

set_option maxRecDepth 32768
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

open Whole (rows spellings literalCount literalTable spelled)

theorem reports : ∀ y ∈ rows.flatten, hit y 'M' = true ∨ hit y 'O' = true := by decide +kernel

theorem obstruction : Obstruction := by
  intro k w p g
  have v := spelled.mpr (show reading (z32.map k) from ⟨markOrder k,w,p,g⟩)
  rw [literalTable] at v
  rcases reports _ v with m|o
  · exact .inl (violates (.inl rfl) m)
  exact .inr (violates (.inr rfl) o)

theorem noRotation : NoRotation := by
  intro k w p g r
  rcases obstruction k w p g with m|o
  · exact m (r _)
  exact o (r _)

theorem census : Census := by
  refine ⟨spellings,literalCount.2,fun _ => spelled,?_⟩
  rw [literalTable]
  decide +kernel

end Zodiac.Connected
