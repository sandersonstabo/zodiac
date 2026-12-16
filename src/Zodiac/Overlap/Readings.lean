import Zodiac.Overlap.Equivalence
import Zodiac.Whole.Enumerations

namespace Zodiac.Overlap

open Rotation

set_option maxRecDepth 24576
set_option maxHeartbeats 72000000

variable {α : Type} [DecidableEq α] {k f : Key α} {x y z : Word} {a : α} {b c : Char}

def fixed (x : Word) :=
  ∀ c ∈ x, c ∉ z32 → c ∈ "N0K".toList

def Reduction : Prop :=
  ∀ (k : Key Char) x, Whole.reading (z32.map k) → fixed x →
    ((∃ g, preserves z32 k g ∧ joint x z32 g) ↔ joint (retain z32 x) z32 k) ∧
    ((∃ g, preserves z32 k g ∧ joint x z32 g ∧ unique x g) ↔
      joint (retain z32 x) z32 k ∧ unique (retain z32 x) k)

end Zodiac.Overlap
