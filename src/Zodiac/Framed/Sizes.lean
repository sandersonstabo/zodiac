import Zodiac.Framed.Statements
import Zodiac.Counting.Statements

namespace Zodiac.Framed

open Rotation Partial

def ForWord (P : Reading → Prop) (u : Word) := ∃ w, (inputs w ⊆ alphabet ∧ P w) ∧ word w = u

def Census : Prop :=
  Counting.Size (ForWord (fun w => ∃ f, Carries f w)) 315625 ∧
  Counting.Size (ForWord (fun w => FitsAt w 1 14)) 270625 ∧
  Counting.Size (ForWord (fun w => FitsAt w 1 26 ∧ ¬Early w)) 573 ∧
  Counting.Size (ForWord (fun w => FitsAt w 1 25 ∧ ¬Early w)) 25 ∧
  Counting.Size (ForWord (fun w => FitsAt w 1 24 ∧ ¬Early w)) 24 ∧
  Counting.Size (ForWord (fun w => Possible w 1)) 271247 ∧
  Counting.Size (ForWord (fun w => Possible w 2 ∧ ¬Possible w 1)) 44378

def InitialCount : Prop :=
  ∀ w, inputs w ⊆ alphabet → Base w → Early w →
    Counting.Size (Beginning w) (if w.n = 'I' then 24 else 23)

end Zodiac.Framed
