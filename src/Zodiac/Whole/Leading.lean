import Zodiac.Whole.Classification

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

def leading (w : Word) :=
  !(w.length == 31 && pair w 0 30 && pair w 4 12) || (atPos w 0 == 'S' && atPos w 4 == 'N')

theorem initial : Initial := by
  intro w h a c
  have z : references.all leading = true := by decide +kernel
  have f := List.all_eq_true.mp z _ (listed h (.add a w) c)
  obtain ⟨_,s,t⟩ := applies c
  change atPos w 0 = atPos w 30 at s
  change atPos w 4 = atPos w 12 at t
  have l : w.length = 31 := by simpa using c.1
  simpa [leading,pair,s,t,l] using f

end Zodiac.Whole
