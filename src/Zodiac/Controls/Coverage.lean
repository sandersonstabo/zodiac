import Zodiac.Controls.Statements

namespace Zodiac.Controls

open Rotation Runs Window

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem consistency : Consistency := by
  unfold Consistency
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

def size : Code → Nat
  | .first => 29
  | .second => 8
  | .printed => 23

theorem cuts (d : Code) : (candidates d).length = size d ∧
    ∀ i ∈ candidates d, blocked (decode d) (window d i) = true := by
  cases d <;> decide +kernel

theorem coverage : Coverage := ⟨(cuts .first).1,(cuts .second).1,(cuts .printed).1⟩

end Zodiac.Controls
