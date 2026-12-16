import Zodiac.Controls.Periods
import Zodiac.Controls.Coverage

namespace Zodiac.Controls

open Rotation Runs Window

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem alphabet : ∀ d, (signs d).map (decode d) ⊆ Partial.alphabet := by
  intro d
  cases d <;> decide +kernel

theorem rejection : Rejection := by
  rintro d i size member k same pad ⟨a,b⟩
  have t := (cuts d).2 i (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),member⟩)
  obtain ⟨c,h,m⟩ := List.any_eq_true.mp t
  have f : (window d i).Sublist (signs d) :=
    (List.take_sublist 32 ((signs d).drop i)).trans (List.drop_sublist i (signs d))
  have z := alphabet d (List.mem_map_of_mem (f.subset h))
  simp at m
  have eq := List.map_eq_map_iff.mp same _ h
  exact m.2 (eq ▸ forced a b (eq.symm ▸ z) m.1)

end Zodiac.Controls
