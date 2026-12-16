import Zodiac.Whole.Forced
import Zodiac.Whole.Angles
import Zodiac.Whole.Distances

namespace Zodiac.Whole

open Rotation Window Inverse
open Forward (Near)
open Grammar (Expr)
open Local (menu joins text headText)

set_option maxRecDepth 32768
set_option maxHeartbeats 98000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {d link : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {q p : Expr} {s : String}

def spellings := references.flatMap outcomes

def passed (y : Word) :=
  y.length == 32 && pair y 0 25 && pair y 1 31 && pair y 5 13 && !pair y 8 25

theorem allChecked : references.all checked = true := by decide +kernel
theorem allPassed : spellings.all passed = true := by decide +kernel
theorem nonempty : references.all (fun w => !(outcomes w).isEmpty) = true := by decide +kernel
theorem sourceCount : references.length = 98 ∧ references.Nodup := by decide +kernel
theorem literalCount : spellings.length = 118 ∧ spellings.Nodup := by decide +kernel

end Zodiac.Whole
