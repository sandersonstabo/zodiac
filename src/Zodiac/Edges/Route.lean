import Zodiac.Edges.Classes

namespace Zodiac.Edges

open Rotation Overlap Transfer Correction
open Inverse (atPos)
open LastRow (orient)
open Forward (Near fill change clean)
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat}
variable {e : Outer} {f : Inner} {g : Cuts} {m : Reading} {r : Action} {s : Char}

def Historic : Prop :=
  Reversal.File ∧ short historic borrowed = Survivor.folded ∧
  ∀ i j : Nat, i < j → j < 34 → tape historic borrowed i j = Flips.projected i j

def lines (i j : Nat) :=
  i < j → tape historic borrowed i j = Flips.projected i j

instance (i j : Nat) : Decidable (lines i j) := by unfold lines;infer_instance

theorem historicRoute : Historic := by
  refine ⟨Reversal.file,by decide +kernel,?_⟩
  have q : ∀ i ∈ List.range 34, ∀ j ∈ List.range 34, lines i j := by decide +kernel
  intro i j l h
  exact q _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr h) l

end Zodiac.Edges
