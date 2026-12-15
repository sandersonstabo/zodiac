import Zodiac.Interior.Statements
import Zodiac.Capacities.Statements

namespace Zodiac.Interior

open Rotation Counting

def Reading (w : Word) :=
  (∀ a ∈ w, a ∈ Partial.alphabet) ∧
  ∃ k : Key Char, z13.map k = w ∧ ∃ p ∈ plans, CanUse k p.mask

def Census : Prop := Size Reading 21589303680

end Zodiac.Interior
